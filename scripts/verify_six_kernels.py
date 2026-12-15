#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Six-Kernel Lean 4.35.0 Independent Verification Script for Pillar 8 (`TorusLRAT` / `PalomarSolution`):
  1. Official Lean 4.35.0 kernel (`lake build` + `VerifyAxioms.lean`)
  2. `leanchecker --fresh PalomarSolution`
  3. `leanchecker-paranoid --fresh PalomarSolution`
  4. `leanexport` -> `con-leche --verified`
  5. `leanexport` -> `con-ron --verified`
  6. `leanexport` -> `nanoda_bin` (strict `unpermitted_axiom_hard_error: true`)
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
TOOLCHAIN_LIB = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\lib\lean")
PROJ = Path(__file__).resolve().parent.parent

EXPORT_DECLS = [
    "PalomarChallenge.target_uncond_peeling_round_bound",
    "PalomarChallenge.target_sat_soundness_z5x5_and_z3x3x3",
    "PalomarChallenge.target_four_torus_witnesses",
    "PalomarChallenge.target_torus15_quotient_rigidity",
    "TorusLRAT.reducible_hereditary",
    "TorusLRAT.peel_rounds_le_card_sub_one",
    "TorusLRAT.reducible_exact_size_subset",
    "TorusLRAT.uncond_sat_encoding_sound",
    "TorusLRAT.reducible_of_elim_order",
    "TorusLRAT.sat_sound_z5x5_K11",
    "TorusLRAT.sat_sound_z3x3x3_K10",
    "TorusLRAT.witness_z5x5_certified",
    "TorusLRAT.witness_z3x3x3_certified",
    "TorusLRAT.witness_z3_x_z5x5_certified",
    "TorusLRAT.witness_z3x3x9_certified",
    "TorusLRAT.torus15_upper_82",
    "TorusLRAT.torus15_size82_classification",
    "TorusLRAT.torus15_size81_ten_le_3",
]


def run_cmd(cmd: list[str], env: dict[str, str], timeout: int = 900, stdout_file: Path | None = None):
    t0 = time.time()
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            p = subprocess.run(cmd, cwd=str(PROJ), env=env, stdout=fh, stderr=subprocess.PIPE, timeout=timeout)
        return p.returncode, "", p.stderr.decode("utf-8", errors="replace"), round(time.time() - t0, 2)
    p = subprocess.run(cmd, cwd=str(PROJ), env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    return p.returncode, p.stdout.decode("utf-8", errors="replace"), p.stderr.decode("utf-8", errors="replace"), round(time.time() - t0, 2)


def main() -> int:
    env = os.environ.copy()
    env["PATH"] = str(TOOLCHAIN_BIN) + os.pathsep + env.get("PATH", "")
    build_lib = PROJ / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = f"{build_lib}{os.pathsep}{TOOLCHAIN_LIB}"
    permitted = ["propext", "Classical.choice", "Quot.sound"]

    receipt_path = PROJ / "kernel_audit_6kernels.json"
    res: dict = {}
    print(f"=== SIX-KERNEL VERIFICATION: {PROJ.name} ===", flush=True)

    # 1. lean (lake build + VerifyAxioms)
    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "lake.exe"), "build", "TorusLRAT", "PalomarSolution", "VerifyAxioms"], env)
    res["1_lean_lake_build"] = {"ok": rc == 0, "rc": rc, "sec": dt}
    print(f"  [1/6] lean (lake build):       {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)
    if rc != 0:
        print(out + "\n" + err)
        return 1

    rc_ax, out_ax, err_ax, dt_ax = run_cmd([str(TOOLCHAIN_BIN / "lake.exe"), "env", "lean", "VerifyAxioms.lean"], env)
    ax_lines = [ln.strip() for ln in out_ax.splitlines() if ln.strip().startswith("'")]
    forbidden = [ln for ln in ax_lines if any(b in ln for b in ("sorryAx", "ofReduceBool", "trustCompiler"))]
    ax_ok = (rc_ax == 0 and len(ax_lines) == 18 and not forbidden)
    res["axiom_audit"] = {"ok": ax_ok, "count": len(ax_lines), "forbidden": forbidden, "sec": dt_ax}
    print(f"  [axioms] VerifyAxioms.lean:    {'PASS' if ax_ok else 'FAIL'} ({len(ax_lines)}/18, {dt_ax}s)", flush=True)
    if not ax_ok:
        print(out_ax + "\n" + err_ax)
        return 1

    # 2. leanchecker --fresh
    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "leanchecker.exe"), "--fresh", "PalomarSolution"], env)
    res["2_leanchecker"] = {"ok": rc == 0, "rc": rc, "sec": dt}
    print(f"  [2/6] leanchecker --fresh:     {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)

    # 3. leanchecker-paranoid --fresh
    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe"), "--fresh", "PalomarSolution"], env)
    res["3_leanchecker_paranoid"] = {"ok": rc == 0, "rc": rc, "sec": dt}
    print(f"  [3/6] leanchecker-paranoid:    {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)

    with tempfile.TemporaryDirectory() as tmpd:
        tmp = Path(tmpd)
        ex_path = tmp / "PalomarSolution.export"
        rc_ex, _, err_ex, dt_ex = run_cmd(
            [str(TOOLCHAIN_BIN / "leanexport.exe"), "PalomarSolution", "--"] + EXPORT_DECLS,
            env, stdout_file=ex_path,
        )
        if rc_ex != 0:
            print(f"  [EXPORT FAIL] {err_ex[:400]}")
            return 1
        sz = ex_path.stat().st_size
        res["leanexport"] = {"ok": sz >= 500, "bytes": sz, "sec": dt_ex, "decls": len(EXPORT_DECLS)}
        print(f"  [export] leanexport:           OK ({sz:,} bytes, {dt_ex}s)", flush=True)

        # 4. con-leche --verified
        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", str(ex_path)], env)
        res["4_con_leche"] = {"ok": rc == 0, "rc": rc, "sec": dt}
        print(f"  [4/6] con-leche --verified:    {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)

        # 5. con-ron --verified
        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-ron.exe"), "--verified", str(ex_path)], env)
        res["5_con_ron_verified"] = {"ok": rc == 0, "rc": rc, "sec": dt}
        print(f"  [5/6] con-ron --verified:      {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)

        # 6. nanoda_bin
        cfg = tmp / "nanoda.json"
        cfg.write_text(json.dumps({
            "export_file_path": str(ex_path),
            "use_stdin": False,
            "permitted_axioms": permitted,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_decl_names": [],
            "pp_options": {"all": False},
            "pp_to_stdout": False,
            "print_success_message": True,
        }, indent=2), encoding="utf-8")
        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "nanoda_bin.exe"), str(cfg)], env)
        res["6_nanoda_bin"] = {"ok": rc == 0, "rc": rc, "sec": dt}
        print(f"  [6/6] nanoda_bin:              {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)

    kkeys = [
        "1_lean_lake_build", "2_leanchecker", "3_leanchecker_paranoid",
        "4_con_leche", "5_con_ron_verified", "6_nanoda_bin",
    ]
    ok_cnt = sum(1 for k in kkeys if res[k]["ok"])
    summary = {
        "project": PROJ.name,
        "toolchain": "leanprover/lean4:v4.35.0",
        "module": "PalomarSolution",
        "exported_decls": EXPORT_DECLS,
        "permitted_axioms": permitted,
        "kernels_passed": ok_cnt,
        "kernels_total": 6,
        "all_ok": (ok_cnt == 6 and res["axiom_audit"]["ok"]),
        "results": res,
    }
    receipt_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"=== FINAL RESULT: {ok_cnt}/6 KERNELS PASSED -> {receipt_path} ===", flush=True)
    return 0 if summary["all_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())

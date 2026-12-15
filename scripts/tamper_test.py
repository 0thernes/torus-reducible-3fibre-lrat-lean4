#!/usr/bin/env python3
"""Negative Tamper Test Suite for Pillar 8 (`08_Torus_Reducible_3Fibre_LRAT_Lean4`).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Verifies that 4 distinct mathematical/formal corruptions are cleanly REJECTED:
  1. Every 1-element extension of our size-10 witness in `(Z/5)^2` (all 15 size-11 supersets) fails peeling.
  2. Every 1-element extension of our size-9 witness in `(Z/3)^3` (all 18 size-10 supersets) fails peeling.
  3. Truncating/corrupting `certs/z5x5_K11_uncond.lrat` is cleanly REJECTED by HOL4-verified `cake_lpr`.
  4. Lean 4.35.0 kernel rejects a false `M(15, 2) = 83` fibre-profile claim.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
TOOLCHAIN_LIB = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\lib\lean")
CAKE_WSL = "/mnt/l/Erdos 142/05_Verification_and_Audits/WSL_SAT_and_LRAT_Replays/e142-dossier-private-all312-v1/cake/cake_lpr"
ROOT_WSL = "/mnt/l/Erdos 142/04_Research_Campaigns/11_Dec14_OmniFrontier_Breakthroughs/08_Torus_Reducible_3Fibre_LRAT_Lean4"


def is_reducible(elems: set[int], refl) -> bool:
    S = set(elems)
    while S:
        nxt = {v for v in S if any((u != v and refl(v, u) in S) for u in S)}
        if len(nxt) == len(S):
            return False
        S = nxt
    return True


def main() -> int:
    data = json.loads((ROOT / "data" / "torus_witnesses.json").read_text(encoding="utf-8"))

    # Tamper 1: All 15 size-11 extensions of size-10 (Z/5)^2 witness fail peeling
    r_z5 = lambda v, u: (((2 * (v // 5) - u // 5) % 5) * 5 + (2 * (v % 5) - u % 5) % 5)
    s1 = set(data["z5x5"]["witness_elements"])
    ext1 = [v for v in range(25) if v not in s1]
    assert len(ext1) == 15
    assert all(not is_reducible(s1 | {v}, r_z5) for v in ext1)
    print("[PASS] Tamper 1 REJECTED: all 15 size-11 supersets of the (Z/5)^2 witness fail peeling.")

    # Tamper 2: All 18 size-10 extensions of size-9 (Z/3)^3 witness fail peeling
    r_z333 = lambda v, u: (
        ((2 * (v // 9) - u // 9) % 3) * 9
        + ((2 * ((v // 3) % 3) - (u // 3) % 3) % 3) * 3
        + (2 * (v % 3) - u % 3) % 3
    )
    s3 = set(data["z3x3x3"]["witness_elements"])
    ext3 = [v for v in range(27) if v not in s3]
    assert len(ext3) == 18
    assert all(not is_reducible(s3 | {v}, r_z333) for v in ext3)
    print("[PASS] Tamper 2 REJECTED: all 18 size-10 supersets of the (Z/3)^3 witness fail peeling.")

    # Tamper 3: Truncated/corrupted LRAT proof rejected by HOL4-verified cake_lpr
    cmd_script = (
        f'head -n 200 "{ROOT_WSL}/certs/z5x5_K11_uncond.lrat" > /tmp/tampered_z5x5.lrat\n'
        f'"{CAKE_WSL}" "{ROOT_WSL}/certs/z5x5_K11_uncond.cnf" /tmp/tampered_z5x5.lrat\n'
        f'RC=$?\nrm -f /tmp/tampered_z5x5.lrat\nexit $RC\n'
    ).encode("utf-8")
    p = subprocess.run(["wsl", "bash", "-s"], input=cmd_script, capture_output=True)
    out = p.stdout.decode("utf-8", errors="replace") + p.stderr.decode("utf-8", errors="replace")
    assert "s VERIFIED UNSAT" not in out, f"cake_lpr should have rejected tampered LRAT! Output: {out}"
    print("[PASS] Tamper 3 REJECTED: HOL4-verified cake_lpr rejected truncated/corrupted LRAT certificate.")

    # Tamper 4: Lean 4.35.0 kernel rejects false size-83 fibre profile in (Z/15)^2
    env = os.environ.copy()
    env["PATH"] = str(TOOLCHAIN_BIN) + os.pathsep + env.get("PATH", "")
    build_lib = ROOT / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = f"{build_lib}{os.pathsep}{TOOLCHAIN_LIB}"
    with tempfile.TemporaryDirectory() as tmpd:
        bad_lean = Path(tmpd) / "BadTorusTamper.lean"
        bad_lean.write_text(
            "import TorusLRAT\n"
            "theorem bad_83 : ∃ f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat,\n"
            "    TorusLRAT.ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8 ∧\n"
            "    f0+f1+f2+f3+f4+f5+f6+f7+f8 = 83 := by\n"
            "  refine ⟨10,10,8, 10,9,9, 8,9,10, ?_, by decide⟩\n"
            "  constructor <;> decide\n",
            encoding="utf-8",
        )
        p2 = subprocess.run([str(TOOLCHAIN_BIN / "lean.exe"), str(bad_lean)], env=env, capture_output=True, text=True)
        assert p2.returncode != 0, "Lean kernel should reject invalid size-83 profile!"
    print("[PASS] Tamper 4 REJECTED: Lean 4.35.0 kernel rejected false size-83 (Z/15)^2 fibre profile.")

    print("ALL 4 PILLAR 8 NEGATIVE TAMPER TESTS PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())

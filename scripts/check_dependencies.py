# SPDX-License-Identifier: Apache-2.0
"""After lake build, check the exact dependencies of the named declarations."""

import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"Classical.choice", "Quot.sound", "propext"}
# Each tuple is sorted. Empty tuples denote declarations with no axioms.
EXPECTED = {
    "TorusLRAT.reducible_hereditary": ('Quot.sound', 'propext'),
    "TorusLRAT.peel_rounds_le_card_sub_one": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.reducible_exact_size_subset": ('Quot.sound', 'propext'),
    "TorusLRAT.uncond_sat_encoding_sound": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.reducible_of_elim_order": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.sat_sound_z5x5_K11": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.sat_sound_z3x3x3_K10": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.witness_z5x5_certified": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.witness_z3x3x3_certified": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.witness_z3_x_z5x5_certified": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.witness_z3x3x9_certified": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.torus15_upper_82": ('Quot.sound', 'propext'),
    "TorusLRAT.torus15_size82_classification": ('Classical.choice', 'Quot.sound', 'propext'),
    "TorusLRAT.torus15_size81_ten_le_3": ('Quot.sound', 'propext'),
    "PalomarChallenge.target_uncond_peeling_round_bound": ('Classical.choice', 'Quot.sound', 'propext'),
    "PalomarChallenge.target_sat_soundness_z5x5_and_z3x3x3": ('Classical.choice', 'Quot.sound', 'propext'),
    "PalomarChallenge.target_four_torus_witnesses": ('Classical.choice', 'Quot.sound', 'propext'),
    "PalomarChallenge.target_torus15_quotient_rigidity": ('Classical.choice', 'Quot.sound', 'propext'),
}
TARGETS = (
    "PalomarChallenge.target_uncond_peeling_round_bound",
    "PalomarChallenge.target_sat_soundness_z5x5_and_z3x3x3",
    "PalomarChallenge.target_four_torus_witnesses",
    "PalomarChallenge.target_torus15_quotient_rigidity",
)
REPORT = re.compile(
    r"'([A-Za-z0-9_.]+)'\s+(?:depends\s+on\s+axioms:\s*\[([^\]]+)\]"
    r"|does\s+not\s+depend\s+on\s+any\s+axioms)"
)


def verify(text):
    """Reject unknown, missing, repeated or malformed reports, including wrapped lines."""
    seen = set()
    end = 0
    for match in REPORT.finditer(text):
        if text[end:match.start()].strip():
            raise ValueError(f"unexpected output near {text[end:end+100]!r}")
        end = match.end()
        name, deps = match.groups()
        if name not in EXPECTED or name in seen:
            raise ValueError(f"unexpected or repeated declaration {name}")
        actual = tuple(sorted(a.strip() for a in deps.split(","))) if deps else ()
        if set(actual) - PERMITTED or actual != EXPECTED[name]:
            raise ValueError(f"{name} expected {EXPECTED[name]}, got {actual}")
        seen.add(name)
    if text[end:].strip():
        raise ValueError(f"unexpected output near {text[end:end+100]!r}")
    if seen != EXPECTED.keys():
        raise ValueError(f"missing reports for {sorted(EXPECTED.keys() - seen)}")


def main():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if sorted(config["theorem_names"]) != sorted(TARGETS) or not set(TARGETS) <= EXPECTED.keys():
        raise ValueError("comparator target list changed")
    if sorted(config["permitted_axioms"]) != sorted(PERMITTED):
        raise ValueError("comparator axiom policy changed")
    source = (ROOT / "VerifyAxioms.lean").read_text(encoding="utf-8")
    commands = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
    if sorted(commands) != sorted(EXPECTED):
        raise ValueError("VerifyAxioms.lean declaration list changed")
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
        cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8",
    )
    print(run.stdout, end="")
    run.check_returncode()
    verify(run.stdout)
    print(f"Verified {len(EXPECTED)} exact dependency reports including {len(TARGETS)} comparator targets.")


if __name__ == "__main__":
    main()

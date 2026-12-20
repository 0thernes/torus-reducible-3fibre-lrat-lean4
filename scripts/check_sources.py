"""Compare the full list and contents of tracked Lean and manuscript files."""
import hashlib
from pathlib import Path
import subprocess
import argparse


def inventory():
    names = subprocess.check_output(["git", "ls-files", "-z"]).split(b"\0")
    rows = []
    for path in sorted(p.decode("utf-8") for p in names if p):
        file = Path(path)
        if (file.suffix.lower() not in {".lean", ".tex", ".bib", ".sty", ".pdf"}
                and file.name not in {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}):
            continue
        if file.is_symlink() or any(c in path for c in "\n\r\\"):
            raise ValueError(f"Unsupported path {path!r}")
        digest = hashlib.sha256(file.read_bytes()).hexdigest()
        rows.append(f"{digest}  {path}\n")
    if not rows:
        raise ValueError("No sources found")
    return "".join(rows).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Rebuild after reviewing the source changes")
    args = parser.parse_args()
    target = Path("SOURCE_MANIFEST.sha256")
    expected = inventory()
    if args.write:
        target.write_bytes(expected)
    elif target.read_bytes() != expected:
        raise SystemExit("Source list or bytes changed. Review the diff before running with --write.")
    print(f"Source inventory matches {len(expected.splitlines())} files.")


if __name__ == "__main__":
    main()

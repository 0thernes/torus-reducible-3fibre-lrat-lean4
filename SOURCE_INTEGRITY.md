# Verifying the Lean sources and paper

Use a clean checkout with Git line-ending conversion disabled. Record the
commit before comparing it with any results or citations. From the root run

~~~sh
git rev-parse HEAD
python3 -I -B scripts/check_sources.py
sha256sum --strict --check SOURCE_MANIFEST.sha256
~~~

The Python check enumerates the tracked files again, so a new source left
out of the list fails as well as a changed file. The last command uses GNU
coreutils to recompute each listed digest independently. CI runs both.

The [source inventory](SOURCE_MANIFEST.sha256) covers Lean files, toolchain
and Lake configuration, LaTeX sources, bibliography and style files, and PDFs.
The [existing checksums](CHECKSUMS.sha256) keep their original scope.
Matching bytes do not establish theorem dependencies, a correspondence
between TeX and PDF, or the truth of any statement. See the [project
guide](README.md) for the mathematical scope and replay steps.

After reviewing a change, stage the intended source paths, run
~~~sh
python3 -I -B scripts/check_sources.py --write
git diff -- SOURCE_MANIFEST.sha256
~~~
The script reads the working bytes of tracked paths. Review the inventory
diff alongside those files and include both in the same commit.

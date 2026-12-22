# Checking the fourteen-direction construction

## What is proved

In [Pattern.lean](../lean/Affine/Pattern.lean), `ShortFree` says that an undirected simple graph has no triangle and each pair of different vertices has at most one common neighbour. The second condition is equivalent to excluding a four-cycle. The graph is a Mathlib `SimpleGraph`. Orders and edge counts use `Nat.card` on the vertex type and on the set of unordered edges.

- [Family.lean](../lean/Affine/Family.lean) constructs a finite graph for every natural index $h$. The paper uses $m=h+1$. The order is $55601(169^h)^2$ and the number of edges is $4640740(169^h)^3$.
- [Comparison.lean](../lean/Affine/Comparison.lean) quantifies over every order threshold $N$ and precision parameter $t$. It gives a graph of order $n>N$ with $e$ edges. For every finite two-colourable graph on $n$ vertices with at most one common neighbour for each distinct pair and $b$ edges, it proves $6018307841(t+1)^2e^2\ge6032412800t^2b^2$. Taking $t$ arbitrarily large gives the interpretation in terms of a limit superior in the article.
- [Average.lean](../lean/Affine/Average.lean) proves the numerical bound for all allowed label sets in all directions, together with the restrictions on equality. It takes the size of the direction index set and an upper bound on each eligible pair count as hypotheses. The reduction of the general graph family to this counting problem is in Section 3. The construction attaining equality is checked separately in Section 2's formalization.
- [Pollard.lean](../lean/Affine/Pollard.lean) proves the truncated sumset inequality. [Small.lean](../lean/Affine/Small.lean) and [Tail.lean](../lean/Affine/Tail.lean) cover the finite range and its infinite complement in the optimization proof. No Python output enters the Lean proofs.

The [printed interfaces](report/statements.txt) give the exact definitions and quantifiers. [Checks.lean](../lean/Checks.lean) guards the axiom lists of all [40 named targets](targets.txt). [claims.json](claims.json) records 20 selected claims. The dependencies are mathematical links between these claims. The full proof terms contain many further intermediate lemmas. The background links identify papers relevant to each passage.

## Offline checks

Start at the root of a clean package with Python 3, Bash 4 or later, GNU coreutils and zstd. Allow 250 MB of temporary storage.

```sh
sha256sum --strict -c SHA256SUMS
python3 -BO check.py | diff -u validation/report/finite.log -
python3 -BO validation/map.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
zstd -dc validation/directions.ndjson.zst > "$work/directions.ndjson"
manifest="$(pwd)/validation/export.sha256"
(cd "$work" && sha256sum -c "$manifest")
python3 -B validation/coverage.py "$work/directions.ndjson" validation/targets.txt
```

The uncompressed export has 241,452,298 bytes and 4,536,847 JSON lines. The inventory checks the versions, target proof bodies, safety flags and declared axioms. Type checking is a separate step below.

## Rebuild and native kernel replay

The commands assume Elan's toolchain-selecting shims are on PATH; a directly prepended binary from another Lean installation will fail the version guards. The sources use Lean 4.34.1 with Mathlib pinned by [lake-manifest.json](../lean/lake-manifest.json). A full reproduction additionally needs Elan, Git, standard build tools and Cargo. First use downloads the pinned dependencies and checker sources; the artifact-only checks above do not require a network connection. Allow ample RAM for a fresh replay of Mathlib.

```sh
export LEAN_NUM_THREADS=2
(cd lean && lake exe cache get && lake build)
(cd lean && lake env lean -j1 -DautoImplicit=false -DwarningAsError=true Checks.lean)
(cd lean && lake env lean -j1 -DautoImplicit=false -DwarningAsError=true Statements.lean | cmp ../validation/report/statements.txt -)
(cd lean && lake env leanchecker --fresh -v Affine)
```

The guards check the exact reported axiom lists. The comparison of printed interfaces detects changes to the recorded statements. The native `leanchecker --fresh` command checks imported proof declarations in a fresh Lean kernel rather than relying on a previous environment.

## Export and external proof checkers

Use writable, separate directories for tools and results. The scripts verify exact repository revisions and reject modified tool checkouts. They do not update an existing checkout to a different revision.

```sh
JOBS=2 bash validation/build.sh . tools
bash validation/check.sh . tools results
ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 bash validation/model.sh tools results
(cd results && sha256sum -c ../validation/export.sha256)
zstd -dc validation/directions.ndjson.zst | cmp results/directions.ndjson -
```

`check.sh` rebuilds the project, compares interfaces and targets, runs the native kernel replay, and exports the target proofs using the pinned exporter. It checks the uncompressed export hash before running coverage and the external checkers. It also exports the control lemma and constructs an altered proof for the negative controls. `model.sh` runs the third checker on the full export and on both controls. The command-local toolchain setting in the last line selects Lean 4.37.0 for con-leche only; the project and exporter use 4.34.1.

### Revisions

- [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), revision `076e8e57707e813375e8f9da8bf989799ace9680`.
- [con-ron](https://github.com/leanprover/con-ron/tree/204009c7a601a060ccbbfb5c823013f36bf48591), revision `204009c7a601a060ccbbfb5c823013f36bf48591`.
- [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25), revision `7aa17cf6d5aca6a298db935f5a317076db2d1e25`.
- [con-leche](https://github.com/leanprover/con-leche/tree/2605918cd2ebcb897eb357b29d3a3b7f8298a31e), revision `2605918cd2ebcb897eb357b29d3a3b7f8298a31e`.

Con-ron is a Rust port of con-leche and shares part of its design. The checker count therefore should not be read as a claim of three unrelated implementations. Nanoda uses the configuration supplied in [nanoda.json](nanoda.json), including its permitted axioms and arithmetic/string extensions.

## Evidence

The [build log](report/lake.log) records 8,951 completed jobs. The fresh native kernel replay `lake env leanchecker --fresh -v Affine` exited with status 0. Its full output is in [leanchecker.log](report/leanchecker.log).

Both con-ron modes ([compiled modules](report/olean.log) and [export](report/con-ron.log)) and [con-leche](report/con-leche.log) accepted 33,622 declaration records. [Nanoda](report/nanoda.log) accepted 35,062 declarations, counting grouped declarations differently. The [inventory](report/coverage.log) contains 40 target proofs with only `propext`, `Classical.choice` and `Quot.sound` among their declared axioms.

The negative control exports `GirFive.improves` separately and replaces the last theorem's proof term with its type expression. All three checkers accepted the original control and rejected the alteration. See [control.log](report/control.log), [model-control.log](report/model-control.log), and the expected rejections from [con-ron](report/wrong-ron.log), [Nanoda](report/wrong-nano.log) and [con-leche](report/wrong-leche.log). Nanoda's rejection is exit 101 with a failed definitional-equality assertion.

The [con-leche model theorem](report/model-proof.log) assumes a `ConLeche.SetTheory` instance and a successful run of the driver's filesystem model. The [run with the exact model arguments](report/model-exact.log) used `con-leche -- directions.ndjson` and exited with status 0. Its argument list matches the model theorem. A native run does not discharge the abstract filesystem or set-theory hypotheses. The separate two-worker run records an additional check. As with every formalization, the definitions and quantifiers should be compared with the mathematical statements in the article.

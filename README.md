# The exponent 3/2 in the Elekes–Szabó problem over the integers

[中文说明及逐节对照](README.zh.md) · [Manuscript](reference/Elekes-Szabo.tex) · [Lean statements](external/Manuscript.lean) · [Kernel replay](audit/verified.log) · [Release v1.0.0](https://github.com/yewensun/elekes-szabo-lean/releases/tag/v1.0.0)

This Lean 4 project proves the uniform incidence bound for non-group-type surfaces over number fields of bounded degree, including the integer case.

Fix positive integers $d,h$ and $\varepsilon>0$. Let $F\in\mathbb C[x,y,z]$ be irreducible of degree at most $d$, with $F_x F_y F_z\ne 0$, and suppose its zero set is not of group type. If $A,B,C$ each have at most $N$ elements and lie in a common number field of degree at most $h$, then

$$
\#\{(x,y,z)\in A\times B\times C : F(x,y,z)=0\}
\le c(d,h,\varepsilon)\,N^{3/2+\varepsilon}.
$$

The constant is uniform in the complex coefficients of $F$ and the choice of field. For integer sets it depends only on $d$ and $\varepsilon$. A quadratic example gives at least $N^{3/2}/6$ incidences for every $N\ge 2$. The upper bound retains $\varepsilon$.

## Read the statements

| Result | Lean entry point |
| --- | --- |
| Theorem 1.2 with local biholomorphic coordinate changes | [ES.elekes_szabo](external/Manuscript.lean) |
| Number fields and integers | [ES.numberFieldES and ES.integerES](external/Complete.lean) |
| Two independently stated targets importing only Mathlib | [ExpectedNumberFieldBound and ExpectedIntegerBound](external/Expected.lean) |
| Lower bound and failure of each smaller exponent | [ES.Sharp.lower_bound and ES.Sharp.defeats_smaller_exponent](ES/Sharp.lean) |
| Sampling chains and power covers | [ES.sampling_chains](ES/WalkSampling.lean) and [ES.Power.oriented_power_cover](ES/CutsOrient.lean) |
| Group type and ramification | [ES.groupType_iff_biholomorphic](ES/Biholomorphic.lean) and [ES.groupType_of_no_mixed](ES/MixedGlobal.lean) |
| Coloring, specialization and relative point counts | [ES.coloredComponents and ES.geometricRelativePoints](external/Manuscript.lean) |
| Corollary 8.1 and square sums and differences | [ES.unrestricted and the ES.Square bounds](external/Complete.lean) |

The proof uses the function-field definition of general type in [UniformBombieriLang.BirationalTypes](Statements/UniformBombieriLang.lean). It checks pluricanonical regularity at discrete valuation rings. The formalization does not construct a separate smooth projective resolution. For the component argument it uses compatible lifts along the coordinate axes and power series specialization. [The section-by-section guide](README.zh.md) describes the differences from the manuscript.

## Reproduce the checks

Use Lean 4.34.1 with the pinned [Lake dependencies](lake-manifest.json), Python 3, a C toolchain, zstd, and either sha256sum or shasum. Allow disk space for Mathlib, the 3.9 GB expanded proof export, the 1.6 GB replay module and the build products.

**From the [complete release ZIP](https://github.com/yewensun/elekes-szabo-lean/releases/download/v1.0.0/Elekes-Szabo-Lean4.zip)**, extract the archive and run these commands in the extracted project directory.

```sh
lake exe cache get
./verify.sh rebuild
```

**From a Git clone or the [source ZIP](https://github.com/yewensun/elekes-szabo-lean/releases/download/v1.0.0/Elekes-Szabo-Source.zip)**, first obtain the pinned arithmetic proof. The replay script checks its SHA-256 digest before use.

```sh
curl -fL --retry 3 -o vendor/UniformBombieriLangProved.solution.ndjson.zst \
  https://math.mit.edu/~drew/alpoge-anon-claude/exports/project-04/UniformBombieriLangProved.solution.ndjson.zst
lake exe cache get
./verify.sh rebuild
```

- `./verify.sh local` checks the Lean library with the five inputs of [ES.Inputs](ES/Main.lean) explicit. This also describes the scope of `lake build ES`.
- `./verify.sh` supplies those inputs, reusing an existing arithmetic replay module if present. [Complete.lean](external/Complete.lean) applies the arithmetic proof and four geometric theorems. The main results require no arithmetic or geometric hypotheses from the caller.
- `./verify.sh rebuild` also regenerates the arithmetic module from the compressed export. An optional second argument supplies a different path to that file.
- After a full build, use `./with-proof lean -R external external/Report.lean` for the statements and axiom report. A client file can use `import Manuscript` with `./with-proof lean MyFile.lean`.

## Verification record

[Recheck.lean](external/Recheck.lean) collected the transitive dependencies of 27 theorems and the two independent targets. Lean replayed 214,188 declarations in an empty kernel environment. The final checks used the two main proofs directly at the independent target types. The only explicit axioms were `propext`, `Classical.choice` and `Quot.sound`.

- [Clean build](audit/clean-build.log) · [Source scan](audit/source.log) · [Library audit](audit/check.log)
- [Arithmetic replay](audit/replay.log) · [Local modules](audit/kernel-local.log) · [External modules](audit/kernel-external.log)
- [Theorem and axiom report](audit/report.log) · [Empty-environment replay](audit/verified.log)

The archive contains [source checksums](MANIFEST.sha256). Run `shasum -a 256 -c MANIFEST.sha256` from the project root. The compressed export has its [own checksums](audit/export.sha256). Local absolute paths in the arithmetic replay log have been shortened for publication.

## Provenance

The arithmetic proof is the [project-04 export](https://math.mit.edu/~drew/alpoge-anon-claude/exports/project-04/UniformBombieriLangProved.solution.ndjson.zst) of the uniform Bombieri–Lang development by Levent Alpöge, Anonymous and Claude. [Replay.lean](external/Replay.lean) checks the exported theorem against the byte-identical upstream statement. The five Geo modules adapt project-04 source files, including a generalization to arbitrary ultrafilter index types.

The [ER](ER) lemmas and parts of the checking infrastructure come from the companion [Elekes–Rónyai formalization](https://github.com/yewensun/elekes-ronyai-lean). The [Lean export reader](vendor/ReadProof.lean) is from Lean 4.36.0, with its [license](vendor/LICENSE), and is compiled here with Lean 4.34.1.

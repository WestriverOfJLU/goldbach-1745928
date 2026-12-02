# The (1+1.745928) Bound in Goldbach’s Problem

Research materials for the preprint *The (1+1.745928) Bound in Goldbach’s Problem via a Quadratic Refinement of Chen’s Weight* by Jianzhao Wang, Taoyu Zhu, and Xidan Song. V9.2 is the current manuscript. [Zenodo's V8 archive](https://doi.org/10.5281/zenodo.24737727) contains the numerical supplement used by V9.2.

[English V9.2 PDF](paper/v9.2_1745928/Goldbach_1745928_V9.2_EN.pdf) · [English V9.2 TeX](paper/v9.2_1745928/Goldbach_1745928_V9.2_EN.tex) · [V8 numerical supplement](numerics/Goldbach_1745928_V8_EN_Numerical_Supplement.zip)

> **Lean status.** The current library proves the reduction from three analytic estimates to the two quantitative bounds and the existence statement. The main theorems still take [RefinedAnalyticBounds](Goldbach1745928/RefinedBound.lean) as a hypothesis. A full unconditional Lean proof of the manuscript is open.

## Paper

The [V8 PDF](paper/v8_1745928/Goldbach_1745928_V8_EN.pdf) and [TeX](paper/v8_1745928/Goldbach_1745928_V8_EN.tex) remain available. The [V7 PDF](paper/v7_1745928/Goldbach_1745928_V7_EN.pdf) and [TeX](paper/v7_1745928/Goldbach_1745928_V7_EN.tex) remain available, as do the [V6 PDF](paper/v6_174602/Goldbach_174602_V6_EN.pdf) and [TeX](paper/v6_174602/Goldbach_174602_V6_EN.tex). The [Chinese companion](paper/zh/Goldbach_174602_CN.pdf) is an earlier reader’s version, with its own [TeX source](paper/zh/Goldbach_174602_CN.tex). The manuscript TeX sources use XeLaTeX.

## Version history

Each manuscript release has its own folder, so the change in the bound is visible in the repository tree.

| Version | Date | Chen count | Factor exponent \(b\) | Restricted count | Manuscript |
| --- | --- | ---: | ---: | ---: | --- |
| V6 | 2026-11-27 | 1.98805 | 0.74602 | \(3/5000\) | [PDF](paper/v6_174602/Goldbach_174602_V6_EN.pdf) · [TeX](paper/v6_174602/Goldbach_174602_V6_EN.tex) |
| V7 | 2026-12-01 | 1.98805 | 0.745928 | \(1/400000\) | [PDF](paper/v7_1745928/Goldbach_1745928_V7_EN.pdf) · [TeX](paper/v7_1745928/Goldbach_1745928_V7_EN.tex) |
| V8 | 2026-12-02 | 1.98819 | 0.745928 | \(1/400000\) | [PDF](paper/v8_1745928/Goldbach_1745928_V8_EN.pdf) · [TeX](paper/v8_1745928/Goldbach_1745928_V8_EN.tex) |
| V9.2 (current) | 2026-12-02 | 1.98819 | 0.745928 | \(1/400000\) | [PDF](paper/v9.2_1745928/Goldbach_1745928_V9.2_EN.pdf) · [TeX](paper/v9.2_1745928/Goldbach_1745928_V9.2_EN.tex) |

V7 lowered the factor exponent from \(0.74602\) to \(0.745928\) and the restricted count from \(3/5000\) to \(1/400000\). V8 raises the ordinary Chen count from \(1.98805\) to \(1.98819\) with the refined directed endpoints, keeping the same factor exponent and restricted count; its numerical supplement packages the same scripts and transcripts as V7. V9.2 revises the author and contact information, references, and presentation. It retains the V8 numerical bounds and supplement. Earlier internal drafts (V1–V5) are not archived here.

## Tighter exponent from the V6 certificates

The [refinement note](paper/notes/tighter-exponent.md) gives the directed margins for factor exponent 0.745928 with normalized restricted count above 1/400000, and for 0.745994 with the original count coefficient 3/5000. It uses the unrounded V6 transcripts and the V6 analytic estimates.

```sh
python numerics/supplement/verify_refined.py
lake --wfail build +Goldbach1745928.RefinedBound
```

Lean checks both scalar margins and derives the corresponding counting consequences under [RefinedAnalyticBounds](Goldbach1745928/RefinedBound.lean).

The [exact grid certificate](Goldbach1745928/ExactGridCertificate.lean) also proves the geometric bound `J < 0.473556412`. It gives factor exponent `0.745923` with a normalized restricted count above `3/500000` using the actual-count estimates.

## Numerical reproduction

Check the supplied rational transcripts and the final inequalities from the repository root. This step uses only the Python standard library.

```sh
python numerics/supplement/verify.py
```

To regenerate all seven transcripts, install NumPy and run the original supplement driver from a POSIX shell or Git Bash. The scripts were tested with Python 3.13.1 and NumPy 2.4.3.

```sh
python -m pip install numpy==2.4.3
bash numerics/supplement/run_all.sh
```

The verifier checks the constants and the final rational comparisons using the stored inputs. The regeneration step recomputes those inputs. Both steps are numerical checks of the manuscript’s estimates.

## Lean 4

Install Lean through [elan](https://github.com/leanprover/elan). The versions of Lean, Mathlib, goldbach-lean and the transitive dependencies are pinned. Run the following commands from the repository root.

```sh
lake exe cache get
lake --wfail build
```

The default `Goldbach1745928` library includes the counting identities and weight inequalities, the finite sieve and convolution reductions, parts of the prime distribution estimates, and the rational endgame. [CorrectionCounting](Goldbach1745928/CorrectionCounting.lean) partitions the actual high-rank correction by the five factor bands. The build was checked with Lean 4.33.0-rc1 on Windows using the pinned dependencies.

The following additional target checks the simplex integration domains and the exact coefficient packing. It links the V6 correction integral to its directed rational upper bound. Recomputing the integer convolution in the kernel uses more memory than the main build.

```sh
lake --wfail build +Goldbach1745928.ExactGridCertificate
lake env lean Goldbach1745928/Audit.lean
```

The certificate combines the per-occupation asymptotic upper bounds with the geometric integral to give the V7 correction estimate. [MarkedCounts](Goldbach1745928/MarkedCounts.lean) proves the signed expansion of the weight and reduces its lower bound to the directed estimates for the eleven counts. [RoughSquareRemoval](Goldbach1745928/RoughSquareRemoval.lean) proves that removing repeated prime factors and the remainder one changes these normalized counts by a quantity tending to zero. The individual sieve estimates, per-occupation upper bounds, distribution transfer above the square-root barrier, and excluded semiprime upper bound remain open in Lean.

[ExcludedTruncation](Goldbach1745928/ExcludedTruncation.lean) proves that the small-product excluded semiprimes contribute `o(H_N)` and that both factors of every remaining excluded semiprime eventually exceed the fixed roughness cutoff used in §6.

[OneLongVariable](Goldbach1745928/OneLongVariable.lean) proves the single completed interval bound of §3.10. The unweighted discrepancy from the reduced residue mean is at most one, and the weighted bound holds for any nonnegative monotone weight.

[OccupationMultiplicity](Goldbach1745928/OccupationMultiplicity.lean) proves the exact factorial multiplicity of the fixed band allocation in §6 and transfers bounds on labelled factor lists to the high-rank correction.

[PhysicalDistribution](Goldbach1745928/PhysicalDistribution.lean) converts the logarithmic inequalities of §3.1 to the four bounds on the actual residue and scales required by Lichtman's distribution estimate.

The historical V6 library remains available under `Goldbach174602/` and can be built with `lake --wfail build Goldbach174602`.

## Cite and reuse

Cite [10.5281/zenodo.24737727](https://doi.org/10.5281/zenodo.24737727) for the V8 manuscript and its numerical supplement. The [V7 DOI](https://doi.org/10.5281/zenodo.24705497) and [V6 DOI](https://doi.org/10.5281/zenodo.24676275) identify the previous releases.

The Lean sources and repository documentation are released under [Apache-2.0](LICENSE). The manuscript files in `paper/` and numerical materials in `numerics/` are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The pinned upstream dependencies retain their own licenses.

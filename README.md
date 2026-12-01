# The (1+1.74602) Bound in Goldbach’s Problem

Research materials for Jianzhao Wang’s preprint *The (1+1.74602) Bound in Goldbach’s Problem via a Quadratic Refinement of Chen’s Weight*. The [archived V6 preprint and numerical supplement](https://doi.org/10.5281/zenodo.24676275) are available on Zenodo.

[English V6 PDF](paper/Goldbach_174602_V6_EN.pdf) · [English V6 TeX](paper/Goldbach_174602_V6_EN.tex) · [Numerical supplement](numerics/README.txt)

> **Lean status.** The main library builds and proves the reduction from three analytic estimates to the two quantitative bounds and the existence statement. The final theorems still take [AnalyticBounds](Goldbach174602/Reduction.lean) as a hypothesis. A full unconditional Lean proof of the manuscript is open.

## Paper

The English PDF and TeX are the original V6 files. The [Chinese companion](paper/zh/Goldbach_174602_CN.pdf) is an earlier reader’s version, with its own [TeX source](paper/zh/Goldbach_174602_CN.tex). Use the English V6 for citations to the proof. The original TeX sources use XeLaTeX with Chinese fonts.

## Tighter exponent from the V6 certificates

The [refinement note](paper/notes/tighter-exponent.md) gives the directed margins for factor exponent 0.745928 with normalized restricted count above 1/400000, and for 0.745994 with the original count coefficient 3/5000. It uses the unrounded V6 transcripts and the V6 analytic estimates.

```sh
python numerics/supplement/verify_refined.py
lake --wfail build +Goldbach174602.RefinedBound
```

Lean checks both scalar margins and derives the corresponding counting consequences under [RefinedAnalyticBounds](Goldbach174602/RefinedBound.lean).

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
lake env lean Audit.lean
```

The main library includes the counting identities and weight inequalities, the finite sieve and convolution reductions, parts of the prime distribution estimates, and the rational endgame. The build above was verified with Lean 4.33.0-rc1 on Windows using the pinned dependency versions.

The following additional targets cover the geometric grid upper bound and exact coefficient packing used for the correction integral.

```sh
lake --wfail build +Goldbach174602.CorrectionPolynomialBound +Goldbach174602.ExactGridPacking
```

To recompute the correction grid's rational upper-bound comparison in the Lean kernel, build the additional arithmetic certificate. This target is more memory-intensive than the main library.

```sh
lake --wfail build +Goldbach174602.ExactGridArithmetic
```

The remaining work includes the distribution transfer above the square-root barrier, the asymptotic bounds for the actual marked counts, and the link between the correction integral and the final computed certificate. This repository contains the checked Lean modules from the project.

## Cite and reuse

Cite the [version-specific Zenodo DOI](https://doi.org/10.5281/zenodo.24676275) for the original English V6 and numerical supplement.

The Lean sources and repository documentation are released under [Apache-2.0](LICENSE). The manuscript files in `paper/` and numerical materials in `numerics/` are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The pinned upstream dependencies retain their own licenses.

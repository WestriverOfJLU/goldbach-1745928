# Tighter factor bounds from the V6 certificates

The [V6 preprint](https://doi.org/10.5281/zenodo.24676275) uses the lower coefficient
`L - K J - K log(1/b)` for the count of primes with a representation
`N = p + rq` and `r <= q^b`. The certificates already give enough room for the following refinements within the V6 argument.

| Factor exponent b | Strict lower limit for the restricted count divided by H_N |
| --- | ---: |
| 0.745928 | 1/400000 |
| 0.745994 | 3/5000 |

The same endpoints give a strict lower limit above 1.98819 for the ordinary Chen count divided by H_N.

## How to obtain the bounds

Take the signed sum of the unrounded component endpoints with the signs in (W), including the saving subtracted from the upper endpoint for S3 and the two gains added to the lower endpoints for S8 and S9. The endpoint is approximately 5.200255158059062. Use the exact J transcript and the exact difference of the upper endpoint for U_* and the lower endpoint for G4.

| Quantity | Convenient directed rational endpoint |
| --- | ---: |
| Lower coefficient L | 5.20025515 |
| Upper coefficient J | 0.473563690 |
| Upper coefficient K | 6.78273257 |

The four-mark density endpoint is approximately 6.782732566852681, strictly below the K in the table. In Sections 4 and 6 of V6, take the approximation errors smaller than the new positive gap to that endpoint. The factor-region argument in Section 6 uses a fixed positive exponent cutoff below b/(1+b), so it applies to both exponents in the table. Its excluded mass remains log(1/b). The signed sieve term and the correction integral use the same parameters and numerical enclosures as V6.

For each b, put `z = (1-b)/(1+b)`. The upper bound used by the verifier is
`2 sum(j=0..7, z^(2j+1)/(2j+1)) + 2 z^17/(17(1-z^2))`. The tail bound follows by bounding the remaining denominators below by 17 and summing a geometric series. Substituting this upper bound gives the certified margins in the table above.

At b = 0.745928 the resulting coefficient is greater than 0.00000267434. At b = 0.745994 it is greater than 0.00060278661. Retaining the published count coefficient therefore calls for the latter exponent. The zero of the formula with the raw endpoints is about 0.74592770405, and a strict positive margin is required to deduce eventual existence.

## Reproduce

```sh
python numerics/supplement/verify_refined.py
```

The verifier uses the unchanged V6 transcripts. The argument uses the V6 analytic estimates, including the four-mark distribution transfer.

## Further tightening by exact convolution

The [Lean certificate](../../Goldbach1745928/ExactGridCertificate.lean) checks the geometric correction again on the same mesh. It multiplies the upward-rounded band coefficients over the integers and divides by the full power of the scale after multiplication. The kernel verifies the upper bound `J < 0.473556412` for the simplex integrals in V6 §6. The occupation list covers every case of ranks 3 through 11 exactly once.

With this upper bound and the same directed endpoints for L and K, the factor exponent `0.745923` gives a strict lower limit for the normalized restricted count above `3/500000`. Lean checks the logarithm bound and the counting deduction under the three V6 estimates for the actual prime counts. In particular, the correction estimate is used in the form `limsup ≤ K J` with the geometric J certified here.

```sh
lake --wfail build +Goldbach1745928.ExactGridCertificate
```

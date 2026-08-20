# Even-Integral

Lean 4 formalisation accompanying *Even integral parts of powers of quadratic Pisot numbers*
([researchgate](https://www.researchgate.net/publication/412747948_Even_integral_parts_of_powers_of_quadratic_Pisot_numbers),
doi:10.13140/RG.2.2.20582.79689).

## Verification

```sh
lake build SZ           # the development
lake test               # re-certify it with `leanprover/comparator`
```

`lake test` runs [`leanprover/comparator`](https://github.com/leanprover/comparator) on
`comparator.json`. It checks, independently of this repository's build, that the
development proves exactly the statements of `Challenge.lean` — the claims restated against
Mathlib alone — using only the three axioms of classical Lean, and that the resulting environment
is re-accepted by the Lean kernel from a fresh export.

Certified, one config per lettered theorem of the paper and every clause of each: Theorem A, that
no quadratic Pisot number greater than `2` lies in `𝒮`, so Dubickas's Problem 5 loses its whole
natural class of candidates; Theorem B, the classification of the quadratic Pisot numbers into
the sets `𝒮` and `𝒵` (the golden mean is the only one in `𝒮`); Theorem C, the exact Pell orbit
of `1 + √2` under its designed multiplier `ξ = (2−√2)/4`, its evenness, and `1 + √2 ∈ 𝒵`; and
Theorem D, designed total divisibility at a general modulus with its composite corollary. The
conditional theorems ship with an instance of their hypothesis, so none of them is vacuous.
[`COMPARATOR.md`](COMPARATOR.md) sets out the full table of compared names.

There is nothing this repository proves that comparator cannot reach: `SZ/` contains no
`native_decide` call, no `sorry` and no cited-literature axiom, so all five cells of the
classification are proved rather than assumed.

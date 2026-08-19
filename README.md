# Even-Integral

Lean 4 formalisation accompanying *Even integral parts of powers of quadratic Pisot numbers*
([researchgate](https://www.researchgate.net/publication/412747948_Even_integral_parts_of_powers_of_quadratic_Pisot_numbers),
doi:10.13140/RG.2.2.20582.79689).

## Verification

```sh
lake build SZ           # the development
lake test               # re-certify it with `leanprover/comparator`
```

`lake test` runs [`leanprover/comparator`](https://github.com/leanprover/comparator) on the three
configs in `comparator/`. It checks, independently of this repository's build, that the
development proves exactly the statements of `Challenge.lean` — the claims restated against
Mathlib alone — using only the three axioms of classical Lean, and that the resulting environment
is re-accepted by the Lean kernel from a fresh export.

Certified: Theorem B, the classification of the quadratic Pisot numbers into Dubickas's sets `𝒮`
and `𝒵` (the golden mean is the only one in `𝒮`); Theorem C, the exact Pell orbit of `1 + √2`
under its designed multiplier `ξ = (2−√2)/4`; and Theorem D, designed total divisibility at a
general modulus. These three are the smallest subset of the paper's Theorems A–D that pulls in
all four: Theorem A is a corollary of Theorem B, and the closing clause of each of C and D is a
corollary of its opening one.
[`comparator/README.md`](comparator/README.md) sets out the config table and spells out the three
derivations.

There is nothing this repository proves that comparator cannot reach: `SZ/` contains no
`native_decide` call, no `sorry` and no cited-literature axiom, so all five cells of the
classification are proved rather than assumed.

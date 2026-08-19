# `SZ/` — Dubickas's sets `𝒮` and `𝒵`

The `𝒮`/`𝒵` landscape of

> [Dub06EO] A. Dubickas, *Even and odd integral parts of powers of a real number*,
> Glasgow Math. J. **48** (2006), 331–336.

`𝒵` is the set of real `α > 1` for which some nonzero real `ξ` makes **every** integral
part `⌊ξ αⁿ⌋`, `n ≥ 1`, even; `𝒮` is its complement in `(1, ∞)`.  At `α = 3/2` the
question "is `α ∈ 𝒵`?" is Mahler's, and open.

Plan: `plans/plan-dubD1.html`.  Note: `plans/note-dubD1-M1.html`.  Parent report:
`plans/report-dubickas.html` §D.1, §D.4, §D.6, §E.3.

⚠️  The corpus already uses **`[Dub06]`** in docstrings (`Bugeaud/Chapter3/*.lean`,
`TShift/CriticalBox.lean`) for a *different* 2006 Dubickas paper — *Arithmetical
properties of powers of algebraic numbers*, Bull. LMS **38**.  This root therefore writes
**`[Dub06EO]`**.

## Headline results

| theorem | statement |
|---|---|
| `SZ.silver_mem_MahlerZ` | `1 + √2 ∈ 𝒵`, witness `ξ = (2-√2)/4` |
| `SZ.floor_silver_pell` | `⌊ξ (1+√2)^{n+1}⌋ = Pell n - [2 ∤ n]` |
| `SZ.quadPisot_mem_S_iff` | the golden mean is the **only** quadratic Pisot number in `𝒮` |
| `SZ.dvd_floor_of_neg` | `a ≡ 0`, `b ≡ 1 (mod m)` ⟹ `m ∣ ⌊ξ αⁿ⌋` for every `n` |
| `SZ.mem_MahlerZ_of_three_le` | `[3, ∞) ⊆ 𝒵`, by an explicit even greedy |
| `SZ.golden_mem_S` | `φ ∈ 𝒮` |

## Modules

```
Defs.lean             𝒵, 𝒮, tail closure; Mahler's question + [Dub06EO] Problem 5 stated
Trace.lean            rec2, its real realisation, the two seed patterns
PellDesign.lean       Pair, the exact floor identity, Theorem C, both conjugate-sign cells
Silver.lean           Pell, Theorem A, the explicit orbit, the {0,1} limit set
Tijdeman.lean         the even greedy and [3,∞) ⊆ 𝒵            (report §D.6)
QuadThm6.lean         S_n ≡ 2 (mod 6) and 1 + √3 ∈ 𝒵
GoldenS.lean          φ ∈ 𝒮
QuadraticDesign.lean  the composite corollary; 2+√5 and 3+√10   (report §D.4)
Classification.lean   IsQuadPisot, Theorem B, the Problem-5 consequence
checks/d1check2.py    the R-6 second implementation and experiment X1 (stdlib only)
```

## Hygiene

Every declaration is `[propext, Classical.choice, Quot.sound]` or less.  No cited axiom, no
`native_decide`, no `sorry`.  Group keys: `dub06_sz_defs`, `dub06_sz_trace`,
`dub06_sz_design`, `dub06_d1_silver`, `dub06_d4_congruence`, `dub06_d6_tijdeman`,
`dub06_quadratic_classification`.

This is not a claim about the source but a checked property: `lake test` runs
`leanprover/comparator` on the three configs in `comparator/`, which re-derives the axiom list
from a fresh kernel replay of the exported environment.  See `comparator/README.md`.

## Cross-check

`python3 SZ/checks/d1check2.py` (~1 min, exact arithmetic, no floats, no repo imports).
Independent of `plans/dubD1-x0-checks.py` in both code and representation.

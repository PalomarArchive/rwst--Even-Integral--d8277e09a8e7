<!--
(C) Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 (public domain).
-->

# Certifying this repository with `comparator`

[`leanprover/comparator`](https://github.com/leanprover/comparator) is a trustworthy judge
for Lean proofs. Here it is used as a **self-audit**: it checks that the development really
proves the statements this repository claims, using only the axioms this repository admits.

Given the challenge (`Challenge.lean`: the statements, importing *Mathlib only*, proofs
`sorry`) and `Solution.lean` (a bare re-export of the development), comparator independently
verifies:

1. **Statement match** — every constant in the transitive closure of the certified
   statements is *identical* in both environments. A definition that had drifted from the one
   in `Challenge.lean` — the `ξ ≠ 0` clause dropped from `MahlerZ`, so that `ξ = 0` puts every
   `α` in `𝒵`; `|β| < 1` dropped from `Pair`, so that it no longer describes a Pisot number;
   `IsQuadPisot` weakened to allow `β = 0`, so that the classification quietly acquires the
   rational integers — is caught here.
2. **Axiom discipline** — the proofs reach for no axiom outside the config's
   `permitted_axioms`.
3. **Kernel replay** — the exported solution environment is re-accepted from scratch by the
   Lean kernel: `lean4export` writes it out, and comparator replays it into a fresh
   environment, without loading any `.olean` at all.

Auditing the certified claims therefore reduces to **reading one file**, `Challenge.lean`.

## The three configs

The paper — *Even integral parts of powers of quadratic Pisot numbers*,
[doi:10.13140/RG.2.2.20582.79689](https://doi.org/10.13140/RG.2.2.20582.79689) — states four
lettered theorems, and they are not independent. The configs name the **smallest subset of
A–D that pulls in all of A–D**: one theorem each for B, C and D, and one config each, so that
a failure names the claim it belongs to.

| Config | Paper | Theorem name | Source module |
| --- | --- | --- | --- |
| `classification.json` | Theorem B | `SZ.quadPisot_mem_S_iff` | `SZ/Classification.lean` |
| `silver.json` | Theorem C | `SZ.floor_silver_pell` | `SZ/Silver.lean` |
| `design.json` | Theorem D | `SZ.dvd_floor_of_neg` | `SZ/PellDesign.lean` |

**Every config permits exactly the same three axioms** — `propext`, `Quot.sound`,
`Classical.choice`, the classical core of Lean, "std3". That uniformity *is* the claim: no
statement certified here rests on a `sorry`, on cited literature, or on native compilation.
It is not a formality — were any of these proofs to start leaning on a cited result,
comparator would report `Illegal axiom detected` for the config that covers it, which is how a
regression in the trust base gets caught rather than by inspection of the prose.

Unlike a development whose headline theorem is discharged by a computation, this one has no
quarantine to describe:

```sh
grep -c native_decide ../SZ/*.lean      # zero, in every module
```

so there is no second solution module, no expensive config, and no boundary between what is
machine-checked and what comparator can reach. The five cells of the classification — the
strong-Pisot cell, Tijdeman's `α ≥ 3` cell, the two sporadic cells `1+√2` and `1+√3`, and the
golden mean on the `𝒮` side — are all *proved* in `SZ/`, so `[Dub06EO]` appears in the
docstrings and nowhere in the axiom lists.

## Why three configs and not four: the omitted statements, and their derivations

Theorem A is a corollary of Theorem B, and the closing clause of each of Theorems C and D is a
corollary of its opening one. Certifying `{B, C, D}` therefore certifies all four. Nothing is
hidden by the reduction; each derivation is a few lines, and here they are.

**Theorem A — no quadratic Pisot number greater than `2` lies in `𝒮` — from Theorem B.**
Since `√5 < 3`, the golden mean `φ = (1+√5)/2` is less than `2`. A quadratic Pisot number
`α > 2` therefore satisfies `α ≠ φ`, and `quadPisot_mem_S_iff` gives `α ∉ 𝒮`. This is the
paper's headline, the one that costs [Dub06EO] Problem 5 — *is there an element of `𝒮`
greater than `2`?* — its whole natural class.

The repository records the corollary as `SZ.quadPisot_notMem_S_of_two_lt`. Certifying it
directly, rather than through `B`, costs one line: add the name to
`comparator/classification.json` and restate it in `Challenge.lean`. It is left out only
because the brief here was the minimal target set.

**Theorem C's remaining clauses — every `⌊ξ(1+√2)ⁿ⌋` is even, hence `1 + √2 ∈ 𝒵` — from the
Pell identity.** From `P₀ = 0`, `P₁ = 1` and `P_{n+2} = 2P_{n+1} + P_n` one gets
`P_{n+2} ≡ P_n (mod 2)`, hence `P_n ≡ n (mod 2)` for every `n`, so `P_n − [n odd]` is even.
By `floor_silver_pell` those integers are exactly the integral parts `⌊ξ(1+√2)^{n+1}⌋`, and
`ξ = (2−√2)/4 ≠ 0` — which is the definition of `1 + √2 ∈ 𝒵`, whose quantifier is `n ≥ 1`.

**Theorem D's closing clause — all but finitely many `⌊ξαⁿ⌋` are composite — from the
divisibility.** `β < 0 < α − β` makes `ξ = −β/(α−β)` positive, and `α > 1`, so `ξαⁿ → ∞` and
`⌊ξαⁿ⌋ > m` from some point on. An integer exceeding `m ≥ 2` and divisible by `m` is
composite.

The repository records these too — `SZ.silver_mem_MahlerZ`, `SZ.even_floor_silver`,
`SZ.eventually_composite` — and any of them can be added to the corresponding config the same
way.

## What the challenge deliberately does *not* restate

`Challenge.lean` re-declares seven objects: `SZ.MahlerZ` and `SZ.S`, the two sets under study;
`SZ.IsQuadPisot` and `SZ.golden`, which Theorem B quantifies over; `SZ.pell`, the sequence
Theorem C computes; and `SZ.Pair` with `SZ.xiDesign`, the hypothesis and the closed-form
multiplier of Theorem D. Nothing else.

The machinery does not appear there — not the integer recurrence `SZ.rec2` that drives every
proof, not the exact floor identity `SZ.floorNeg` it feeds, not the even greedy of
`SZ/Tijdeman.lean`, not the `(mod 6)` bookkeeping of `SZ/QuadThm6.lean`, not the
Fibonacci-parity obstruction of `SZ/GoldenS.lean`. That is not an omission but the shape of
the result: the whole trace apparatus is *quantified away* before comparator ever sees a
statement. Its correctness is nowhere assumed either — the development consists of ordinary
Lean theorems, and step 3 re-checks them in the kernel along with everything else in the
transitive closure of the certified statements.

One module suffices for the challenge. Six of the seven definitions are one-liners; the
seventh, `SZ.pell`, is compiled by pattern matching, and its auxiliaries (`SZ.pell.match_1`,
`SZ.pell._f`) are generated afresh in `Challenge.lean` exactly as they are in `SZ/Silver.lean`
— the statement match confirms it — so there is no matcher sharing whose module structure the
challenge would have to mirror.

## Install

Comparator is a Lake dependency (`lakefile.lean`), so Lake builds it and `lean4export` at this
project's toolchain — nothing to install by hand:

```sh
lake build comparator lean4export
```

`landrun` is the one exception: it has no pinned release, so build it from source. It uses
**Landlock**, so this is **Linux-only** (check with `grep LANDLOCK /boot/config-$(uname -r)`);
building it needs [Go](https://go.dev/dl/).

```sh
git clone https://github.com/Zouuup/landrun && cd landrun
go build -o ~/.local/bin/landrun cmd/landrun/main.go   # ensure ~/.local/bin is on PATH
```

## Run

```sh
lake build Challenge Solution                 # prebuild: the sandbox has no network
lake test                                     # runs comparator on all three configs
```

A successful run prints `Your solution is okay!` once per config. To run a single config:

```sh
lake test -- comparator/silver.json
```

The whole library is cheap — `SZ/` builds in a few seconds on top of Mathlib — so there is no
reason to run the configs selectively other than to isolate a failure.

Each binary can be overridden by environment variable — `COMPARATOR_BIN`,
`COMPARATOR_LEAN4EXPORT`, `COMPARATOR_LANDRUN` — which is also how to substitute
comparator's `scripts/fake-landrun.sh` shim on a machine without Landlock. That shim does
**not** sandbox anything; it still exercises the statement match, the axiom check and the
kernel replay, which are the three properties that matter for a self-audit.

## A note on the sandbox

Comparator's threat model targets an *adversarial* solution: it sandboxes every build with
`landrun` and, for full hardening against a known landrun escape (fixed in Linux 7.1), asks
to be wrapped in

```sh
systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pty -E PATH="$PATH" \
  --working-directory "$(pwd)" -- bash -c 'lake test'
```

Here the solution is our own code, so the sandbox is belt-and-braces; the load-bearing
guarantees are the statement match, the axiom check, and the independent kernel replay.

## References

* **[Dub06EO]** A. Dubickas, *Even and odd integral parts of powers of a real number*,
  Glasgow Math. J. **48** (2006) 331–336.
* **[DubA06]** A. Dubickas, *On the limit points of the fractional parts of powers of Pisot
  numbers*, Arch. Math. (Brno) **42** (2006) 151–158.
* **[Mah68]** K. Mahler, *An unsolved problem on the powers of 3/2*, J. Austral. Math. Soc.
  **8** (1968) 313–321.
* **[Tij72]** R. Tijdeman, *Note on Mahler's 3/2-problem*, K. Norske Vidensk. Selsk. Skr.
  **16** (1972) 1–4.

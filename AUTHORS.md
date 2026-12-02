# Authors & Attribution

## Lean 4 Formalization & Open-Research Milestone

- **Christopher Hamilton** ([`github.com/hamiltoneyeinc/erdos504-lean`](https://github.com/hamiltoneyeinc/erdos504-lean), `christopherhamiltonresearch@gmail.com`) — Partial pure-kernel Lean 4 (`v4.33.1`, Mathlib `v4.33.1`) formalization toward Erdős Problem #504 (Blumenthal's minimax-angle problem, `FormalConjectures/ErdosProblems/504.lean`, `JSP-000404`). All 19 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, and zero `native_decide` / `bv_decide`, and pass sequential `leanchecker` replay across all 10 declaration-bearing modules (`Erdos504.Defs` through `Erdos504.Main`).
- **Scope notice:** This repository formalizes all 5 classical theorems of `FormalConjectures/ErdosProblems/504.lean` (including the $2^n - 1$ endpoint), all of Sendov's Band 1 ($2^{n-1} < N \le 2^{n-1} + 2^{n-3}$) for every $n \ge 3$, the entire upper half of Band 2 ($3 \cdot 2^{n-2} < N \le 2^n$) for every $n \ge 3$, complete Sendov for $N \le 16$, and new planar/transversal reductions isolating the sole remaining open band ($5 \cdot 2^{n-3} < N \le 3 \cdot 2^{n-2}$, $n \ge 5$) via `Erdos504.sendov_of_tb_bound`. Because Sendov's 1995 lower bound for general non-dyadic $N \ge 17$ has an unresolved gap in Lemma 4.1 (see [`TheJustinSunPrize/awards#5656`](https://github.com/TheJustinSunPrize/awards/issues/5656)), **this repository does not claim a complete resolution for all $N$ of `JSP-000404` and is published strictly as a verified open-research milestone**.
- **AI assistance disclosure:** Formalization engineering, proof exploration, and verification scripting were assisted by Gemini 4 Neon, Anthropic Claude (Opus 5.5), and OpenAI Codex (GPT-6.2 Sol). Every claimed theorem is machine-checked inside the Lean 4 kernel and replayed by `leanchecker`.

## Classical Mathematical Attribution

- **George Szekeres** (1941): *"On an extremum problem in the plane"*, American Journal of Mathematics **63** (1941), 208–210, DOI [`10.2307/2371290`](https://doi.org/10.2307/2371290) — lower bound for $N > 2^n$ and $\varepsilon$-sharp upper construction at $N = 2^t$.
- **Paul Erdős and George Szekeres** (1960): *"On some extremum problems in elementary geometry"*, Annales Universitatis Scientiarum Budapestinensis de Rolando Eötvös Nominatae, Sectio Mathematica **3–4** (1960/61), 53–62 — exact minimax angle at $N = 2^n$ and $N = 2^n - 1$ ($n \ge 3$).
- **Blagovest Sendov** (1992, 1993, 1995): *"On a conjecture of P. Erdős and G. Szekeres"* / *"Angles in the plane"* — $\varepsilon$-sharp non-dyadic constructions ($5 \cdot 2^{n-3}$) and conjectured formula for all $N$ (gap in general Lemma 4.1 documented in [`TheJustinSunPrize/awards#5656`](https://github.com/TheJustinSunPrize/awards/issues/5656)).
- **Google DeepMind `formal-conjectures`**: Upstream Lean 4 target definitions and statements in [`FormalConjectures/ErdosProblems/504.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/504.lean).

## License

MIT License — see [`LICENSE`](LICENSE).

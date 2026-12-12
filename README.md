# Differential Transcendence of Borel Transforms of Infinite-Pole Meromorphic Functions (Lean 4)

Complete, **unconditional** formal verification in **Lean 4.36.0** that if $f(z) = \sum_{n \ge 0} a_n z^n$ is **any** meromorphic function on $\mathbb{C}$, analytic at $0$, with infinitely many genuine poles ($\operatorname{ord}_\omega(f) < 0$), then its Borel transform
\[
\mathcal{B}f(z) = \sum_{n \ge 0} \frac{a_n}{n!} z^n
\]
satisfies no nontrivial algebraic differential equation over $\mathbb{C}(z)$.

In particular, this unconditionally certifies the **Pak–Yeliussizov Conjecture** (Pak, ICM 2018, Open Problem 2.4; Bostan–Jiménez-Pastor 2020) for every globally meromorphic ordinary generating function on $\mathbb{C}$ with infinitely many poles — including $\tan(z)$, $\sec(z)$, Bernoulli germs $z/(e^z-1)$, Weierstrass $\wp_\Lambda(z) - z^{-2}$ for every lattice $\Lambda$, every nonconstant elliptic function, Jacobi $\operatorname{sn}/\operatorname{cn}/\operatorname{dn}$, and every nonrational globally meromorphic solution of Painlevé I, II, and IV.

## Main Formalized Theorem (`MeromorphicBorelMain.lean`)

In namespace `MeromorphicBorel`:

```lean
theorem meromorphic_inf_poles_borel_noADE
    {f : ℂ → ℂ} (hm : MeromorphicOn f Set.univ)
    (h₀ : AnalyticAt ℂ f 0) (hi : (poles f).Infinite) : NoADE (borel f)
```

- **Zero extra hypotheses:** no growth-order bound, no periodicity assumption, no bound on pole multiplicities, **and no transcendence assumption on $\pi$**.
- **22 modules**, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `@[extern]`.
- **Kernel audit:** compiled with `warningAsError = true` and fresh-replayed with `leanchecker --fresh -v Verify`; all 30 `#print axioms` reports depend solely on `[propext, Classical.choice, Quot.sound]`.

## Reproducing Verification

Requires Lean `v4.36.0` (managed automatically by `elan` via `lean-toolchain`):

```sh
bash verify_lean.sh
```

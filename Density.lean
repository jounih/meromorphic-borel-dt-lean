import Core
open UniversalBorel Filter Topology MvPolynomial
noncomputable section
namespace MeromorphicBorel

def Good {d : ℕ} (l : ℕ → ℂ) (x : Fin d → ℂ) :=
  (∀ i, x i ∈ Set.range l) ∧ Function.Injective x ∧ UniversalBorel.Unique l x

theorem dense_good {l : ℕ → ℂ} (hl : Tendsto l atTop (𝓝 0)) (hi : Function.Injective l)
    (hn : ∀ n, l n ≠ 0) {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (hp : ∀ x, Good l x → eval x p = 0) : p = 0 := by
  induction d with
  | zero =>
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hp x ⟨fun i => i.elim0, fun i => i.elim0, fun y _ _ =>
      ⟨congrArg bag (Subsingleton.elim y x), fun i => i.elim0⟩⟩
  | succ d ih =>
    let q := finSuccEquiv ℂ d p
    have spec (x : Fin d → ℂ) (a : ℂ) :
        (q.map (eval x)).eval a = eval (Fin.cons a x) p := by
      rw [Polynomial.eval_map, ← eval_C (f := x) a, Polynomial.eval₂_at_apply,
        eval_polynomial_eval_finSuccEquiv, eval_C]
      rfl
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    let a := y 0
    have he : Polynomial.eval (C a) q = 0 := by
      apply ih
      intro x hx
      have hz : q.map (eval x) = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        obtain ⟨N,hN⟩ := eventually_atTop.mp
          (unique_rep_inductive hl hn x hx.1 hx.2.1 hx.2.2)
        apply (Set.infinite_range_of_injective (hi.comp (add_right_injective N))).mono
        rintro _ ⟨n,rfl⟩
        obtain ⟨hu,hd,_⟩ := hN (N+n) (Nat.le_add_right N n)
        change Polynomial.eval (l (N+n)) (q.map (eval x)) = 0
        rw [spec]
        apply hp _ ⟨?_,hd,hu⟩
        intro i
        cases i using Fin.cases
        · exact Set.mem_range_self _
        · exact hx.1 _
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hz, Polynomial.eval_zero]
    have hh := congrArg (eval (Fin.tail y)) he
    unfold q at hh
    rw [eval_polynomial_eval_finSuccEquiv, eval_C, map_zero] at hh
    have hy : Fin.cases a (Fin.tail y) = y := by
      funext i
      cases i using Fin.cases <;> rfl
    rwa [hy] at hh

theorem good_form_zero {l : ℕ → ℂ} (hl : Tendsto l atTop (𝓝 0)) (hi : Function.Injective l)
    (hn : ∀ n, l n ≠ 0) {d r : ℕ}
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin d => Fin (r+1) → ℂ) ℂ)
    (h : ∀ x : Fin d → ℂ, Good l x → T (fun i => v r (x i)) = 0) : T = 0 := by
  classical
  let e := fun j : Fin (r+1) => (Pi.single j (1 : ℂ) : Fin (r+1) → ℂ)
  let p : MvPolynomial (Fin d) ℂ :=
    ∑ u : Fin d → Fin (r+1), (∏ i, X i ^ (u i).val) * C (T (fun i => e (u i)))
  have he (x : Fin d → ℂ) : eval x p = T (fun i => v r (x i)) := by
    have hv (t : ℂ) : v r t = ∑ j : Fin (r+1), t^j.val • e j := by
      funext j
      simp [Finset.sum_apply, e, Pi.single_apply, v]
    simp_rw [hv]
    rw [T.map_sum (fun i j => x i ^ j.val • e j)]
    simp only [p, map_sum, map_mul, map_prod, map_pow, eval_X, eval_C]
    apply Finset.sum_congr rfl
    intro u _
    rw [T.map_smul_univ (fun i => x i ^ (u i).val) (fun i => e (u i))]
    rfl
  have hz := dense_good hl hi hn p fun x hx => (he x).trans (h x hx)
  apply vandermonde_span_kills_form
  intro x
  rw [← he, hz, map_zero]
end MeromorphicBorel

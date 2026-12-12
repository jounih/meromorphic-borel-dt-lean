import Assignments
import Expansion
open UniversalBorel Filter Topology Polynomial
noncomputable section
namespace MeromorphicBorel

variable {l : ℕ → ℂ} {E : ℂ → ℂ} (A : Disk l E) {n r d p : ℕ}
  {δ : ℝ} {x : Fin (d+1) → ℂ}

def degSum (Q : ℂ → Polynomial ℂ) (x : Fin n → ℂ) := ∑ i, (Q (x i)).natDegree
def lcProd (Q : ℂ → Polynomial ℂ) (x : Fin n → ℂ) := ∏ i, (Q (x i)).leadingCoeff

theorem perm_top (c : Polynomial ℂ) (hc : c.natDegree ≤ p)
    (j : Fin n → Fin (r+1)) (Q : ℂ → Polynomial ℂ) (u : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (polyTerm c j Q (u ∘ σ)).natDegree ≤ p + degSum Q u ∧
    (polyTerm c j Q (u ∘ σ)).coeff (p + degSum Q u) =
      c.coeff p * ((∏ i, v r (u (σ i)) (j i)) * lcProd Q u) := by
  have h := product_top Finset.univ
    (fun i => jetPoly (u (σ i)) (Q (u (σ i))) (j i).val)
    (fun i => (Q (u (σ i))).natDegree) (fun _ => (jetPoly_top _ _ _).1)
  rw [Equiv.sum_comp σ (fun i => (Q (u i)).natDegree)] at h
  simp only [polyTerm, Function.comp_apply, degSum]
  rw [coeff_mul_add_eq_of_natDegree_le hc h.1,h.2]
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hc h.1),?_⟩
  simp_rw [(jetPoly_top _ _ _).2]
  rw [Finset.prod_mul_distrib,Equiv.prod_comp σ (fun i => (Q (u i)).leadingCoeff)]
  rfl

def goalAt (x : Fin (d+1) → ℂ) (p : ℕ) (hp : 0 < δ) : Target :=
  ⟨l,d,∑ i, x i,p + degSum A.Q x,δ,hp⟩

theorem lower_product (hp : 0 < δ) (hb : A.b + (↑(d+1 : ℕ) : ℝ)*A.b ≤ δ)
    (hn : n ≤ d) (c : Polynomial ℂ) (j : Fin n → Fin (r+1)) :
    Cert (goalAt A x p hp) (fun z => c.eval z * ∏ i, iteratedDeriv (j i).val E z) 0 := by
  simp_rw [expand_product A c j]
  have h (y : Fin n → A.s) : Cert (goalAt A x p hp) (term A c j y) 0 := by
    apply small_cert (short_sum hn (fun i => (y i).val) (fun i => A.rates_mem _))
    exact (term_growth A c j y).mono (by have := A.pos; positivity)
      (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hn.trans (Nat.le_succ _))) A.pos.le) _) hb)
  simpa using Cert.sum Finset.univ (term A c j) (fun _ => 0) (fun i _ => h i)

theorem top_product (hp : 0 < δ) (hb : A.b + (↑(d+1 : ℕ) : ℝ)*A.b ≤ δ)
    (hx : Good l x) (hin : ∀ i, x i ∈ A.s)
    (c : Polynomial ℂ) (hc : c.natDegree ≤ p) (j : Fin (d+1) → Fin (r+1)) :
    Cert (goalAt A x p hp) (fun z => c.eval z * ∏ i, iteratedDeriv (j i).val E z)
      (lcProd A.Q x * (d+1).factorial * (c.coeff p * polar j (fun i => v r (x i)))) := by
  classical
  let F := fun y : Fin (d+1) → A.s =>
    if (∑ i, (y i).val) = ∑ i, x i then
      (polyTerm c j A.Q (fun i => (y i).val)).coeff (p + degSum A.Q x) else 0
  have aux (y : Fin (d+1) → A.s) :
      Cert (goalAt A x p hp) (term A c j y) (F y) := by
    let u := fun i => (y i).val
    have hu (i) : u i ∈ rates l := A.rates_mem _
    by_cases hn : ∀ i, u i ≠ 0
    · rw [pure_term A c j y hn]
      apply pure_poly (t := goalAt A x p hp) _ ⟨u,hu,rfl⟩
      intro e
      obtain ⟨σ,hσ⟩ := assignment_perm hx u hu e
      change (polyTerm c j A.Q u).natDegree ≤ p + degSum A.Q x
      rw [show u = x ∘ σ from funext hσ]
      exact (perm_top c hc j A.Q x σ).1
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have he : (∑ i, u i) ≠ ∑ i, x i := fun e => (hx.2.2 u hu e).2 i hi
    have hs : (∑ i, u i) ∈ sums l d := by
      refine ⟨fun k => u (i.succAbove k),fun k => hu _,?_⟩
      rw [Fin.sum_univ_succAbove u i,hi,zero_add]
    unfold F
    rw [ite_eq_right he]
    exact small_cert hs ((term_growth A c j y).mono (by have := A.pos; positivity) hb)
  have h := Cert.sum Finset.univ (term A c j) F (fun i _ => aux i)
  rw [perm_sum hx A.rates_mem hin F (by intro y hy; exact ite_eq_right hy)] at h
  simp_rw [expand_product A c j]
  suffices (∑ σ : Equiv.Perm (Fin (d+1)), F (fun i => ⟨x (σ i),hin _⟩)) =
      lcProd A.Q x * (d+1).factorial * (c.coeff p * polar j (fun i => v r (x i))) by
    rw [this] at h
    exact h
  rw [show lcProd A.Q x * (d+1).factorial * (c.coeff p * polar j (fun i => v r (x i))) =
    c.coeff p * (((d+1).factorial : ℂ) * polar j (fun i => v r (x i)) * lcProd A.Q x) by ring,
    polar_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  unfold F
  rw [ite_eq_left (Equiv.sum_comp σ x)]
  exact (perm_top c hc j A.Q x σ).2

open MvPolynomial in
theorem disk_noADE (hl : Tendsto l atTop (𝓝 0)) (hi : Function.Injective l)
    (hn : ∀ i, l i ≠ 0)
    (disks : ∀ (d : ℕ) (x : Fin (d+1) → ℂ), Good l x → ∀ δ : ℝ, 0 < δ →
      ∃ A : Disk l E, (∀ i, x i ∈ A.s) ∧ A.b + (↑(d+1 : ℕ) : ℝ)*A.b ≤ δ) :
    NoADE E := by
  classical
  intro r P hP
  by_contra! hz
  obtain ⟨a,ha,hmax⟩ := P.support.exists_max_image Finsupp.degree (support_nonempty.mpr hP)
  have hD : P.totalDegree = Finsupp.degree a :=
    le_antisymm (Finset.sup_le hmax) (le_totalDegree ha)
  cases he : Finsupp.degree a with
  | zero =>
    have e := totalDegree_eq_zero_iff_eq_C.mp (hD.trans he)
    have h : P.coeff 0 = 0 := by
      apply Polynomial.funext
      intro z
      specialize hz z
      rw [e,MvPolynomial.eval₂_C] at hz
      rw [Polynomial.eval_zero]
      exact hz
    apply hP
    rw [e,h,map_zero]
  | succ d =>
    let s := P.support.filter (fun m => Finsupp.degree m = d+1)
    have hs : s.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩⟩
    obtain ⟨p,j,hj,ht⟩ := top_form (D := d+1) s hs
      (fun _ h => (Finset.mem_filter.mp h).2) (fun m => P.coeff m)
      (fun _ h => mem_support_iff.mp (Finset.mem_filter.mp h).1)
    apply ht
    apply good_form_zero hl hi hn
    intro x hx
    obtain ⟨δ,hδ,kill⟩ := extraction_test hl (good_outside hl hx)
    obtain ⟨B,hin,hb⟩ := disks d x hx δ hδ
    let K := lcProd B.Q x * ((d+1).factorial : ℂ)
    have hK : K ≠ 0 := by
      apply mul_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      obtain ⟨k,hk⟩ := hx.1 i
      exact Polynomial.leadingCoeff_ne_zero.mpr (B.nz _ (hin i) (hk ▸ hn k))
    let y := fun (z : ℂ) (i : Fin (r+1)) => iteratedDeriv i.val E z
    let F := fun (m : Multi r) (z : ℂ) => (P.coeff m).eval z * m.prod (fun i k => y z i ^ k)
    let w := fun m => (P.coeff m).coeff p * polar (j m) (fun i => v r (x i))
    have aux (m : Multi r) (hm : m ∈ P.support) :
        Cert (goalAt B x p hδ) (F m) (if Finsupp.degree m = d+1 then K*w m else 0) := by
      by_cases h : Finsupp.degree m = d+1
      · obtain ⟨hc,hm'⟩ := hj m (Finset.mem_filter.mpr ⟨hm,h⟩)
        rw [ite_eq_left h]
        unfold F
        simp_rw [← hm']
        exact top_product B hδ hb hx hin _ hc _
      · have hm' := hmax m hm
        have le : Finsupp.degree m ≤ d := by omega
        obtain ⟨u,hu⟩ := index_exists m rfl
        rw [ite_eq_right h]
        unfold F
        simp_rw [← hu]
        exact lower_product B hδ hb le _ u
    have h := Cert.sum P.support F _ aux
    rw [← Finset.sum_filter, ← Finset.mul_sum] at h
    have hzero : ∀ z, ∑ m ∈ P.support, F m z = 0 := by
      intro z
      specialize hz z
      rw [eval₂_eq] at hz
      exact hz
    have hw := (mul_eq_zero.mp (kill _ _ _ h hzero)).resolve_left hK
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact hw

end MeromorphicBorel

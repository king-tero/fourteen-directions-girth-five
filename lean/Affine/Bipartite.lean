import Affine.Pattern

namespace GirFive
open Finset

namespace BipartiteProof

private theorem relation_bound {X Y : Type} [Fintype X] [Fintype Y]
    (A : Finset X) (B : Finset Y) (R : X → Y → Prop) [DecidableRel R]
    (hq : ∀ x y u v, x ≠ y → R x u → R y u → R x v → R y v → u=v) :
    (∑ u ∈ B, #(A.filter (fun x => R x u)))^2 ≤
      #B * ((∑ u ∈ B, #(A.filter (fun x => R x u))) + #A^2) := by
  classical
  let f := fun u => #(A.filter (fun x => R x u))
  let c := fun x y => #(B.filter (fun u => R x u ∧ R y u))
  have hid : (∑ u ∈ B, f u ^ 2) = ∑ x ∈ A, ∑ y ∈ A, c x y := by
    calc
      _ = ∑ u ∈ B, ∑ x ∈ A, ∑ y ∈ A, if R x u ∧ R y u then 1 else 0 := by
        apply sum_congr rfl
        intro u hu
        simp only [f, card_filter, pow_two, sum_mul, mul_sum]
        apply sum_congr rfl
        intro x hx
        apply sum_congr rfl
        intro y hy
        by_cases h₁ : R x u <;> by_cases h₂ : R y u <;> simp [h₁,h₂]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
        simp only [c, card_filter]
  have hoff {x y : X} (hxy : x ≠ y) : c x y ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    rcases mem_filter.mp hu with ⟨_,hxu,hyu⟩
    rcases mem_filter.mp hv with ⟨_,hxv,hyv⟩
    exact hq x y u v hxy hxu hyu hxv hyv
  have hdiag (x : X) : c x x = #(B.filter (R x)) := by simp [c]
  have hrow (x : X) (hx : x ∈ A) :
      (∑ y ∈ A, c x y) ≤ #(B.filter (R x)) + #A := by
    calc
      _ ≤ ∑ y ∈ A, ((if y=x then #(B.filter (R x)) else 0)+1) := by
        apply sum_le_sum
        intro y hy
        by_cases h : y=x
        · subst y
          simp only [hdiag, ite_true]
          omega
        · simpa [h] using hoff (Ne.symm h)
      _ = _ := by simp [sum_add_distrib,hx]
  have hinc : (∑ x ∈ A, #(B.filter (R x))) = ∑ u ∈ B, f u := by
    simp only [card_filter, f]
    rw [sum_comm]
  have hsq : (∑ u ∈ B, f u^2) ≤ (∑ u ∈ B, f u) + #A^2 := by
    rw [hid]
    calc
      _ ≤ ∑ x ∈ A, (#(B.filter (R x)) + #A) := sum_le_sum hrow
      _ = _ := by rw [sum_add_distrib,hinc]; simp [pow_two]
  have hc := sq_sum_le_card_mul_sum_sq (s := B) (f := f)
  exact hc.trans (Nat.mul_le_mul_left #B hsq)

private theorem numeric {a b e n : ℕ} (hab : a ≤ b) (hn : a+b ≤ n)
    (he : e^2 ≤ b*(e+a^2)) : 8*e^2 ≤ n^3+8*n*e := by
  have hmain : 8*a^2*b ≤ (a+b)^3 := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    nlinarith [Nat.zero_le (a^2*c),Nat.zero_le (a*c^2),Nat.zero_le (c^3)]
  have hp : (a+b)^3 ≤ n^3 := Nat.pow_le_pow_left hn 3
  have hb : b ≤ n := by omega
  have hbe := Nat.mul_le_mul_right e hb
  nlinarith

private theorem graph_side {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (A B : Finset V) (hbip : G.IsBipartiteWith A B)
    (hq : ∀ x y u v, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u=v) :
    #G.edgeFinset^2 ≤ #B*(#G.edgeFinset+#A^2) := by
  classical
  have hd (u : V) (hu : u ∈ B) : #(A.filter (fun x => G.Adj x u)) = G.degree u := by
    have hf : A.filter (fun x => G.Adj x u) = G.neighborFinset u := by
      ext x
      simp only [mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h
        exact h.2.symm
      · intro h
        exact ⟨hbip.symm.mem_of_mem_adj hu h,h.symm⟩
    rw [hf,G.card_neighborFinset_eq_degree]
  have he : (∑ u ∈ B, #(A.filter (fun x => G.Adj x u))) = #G.edgeFinset := by
    calc
      _ = ∑ u ∈ B, G.degree u := sum_congr rfl hd
      _ = _ := by
        simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using
          SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip.symm
  have h := relation_bound A B G.Adj hq
  rwa [he] at h

end BipartiteProof


theorem bipartite_bound {V : Type} [Finite V] (G : SimpleGraph V) (hc : G.Colorable 2)
    (hq : ∀ x y u v, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u=v) :
    8 * Nat.card G.edgeSet ^ 2 ≤ Nat.card V ^ 3 + 8 * Nat.card V * Nat.card G.edgeSet := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨s,t,hst⟩ := SimpleGraph.IsBipartite.exists_isBipartiteWith hc
  let A := s.toFinset
  let B := t.toFinset
  have hbip : G.IsBipartiteWith A B := by simpa [A,B] using hst
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp hst.disjoint (by simpa [A] using hx) (by simpa [B] using hy)
  have hn : #A+#B ≤ Fintype.card V := by
    rw [← card_union_of_disjoint hd]
    exact card_le_univ _
  simp only [Nat.card_eq_fintype_card,G.card_edgeSet]
  by_cases hab : #A ≤ #B
  · exact BipartiteProof.numeric hab hn (BipartiteProof.graph_side G A B hbip hq)
  · have hba : #B ≤ #A := by omega
    exact BipartiteProof.numeric hba (by omega) (BipartiteProof.graph_side G B A hbip.symm hq)

end GirFive

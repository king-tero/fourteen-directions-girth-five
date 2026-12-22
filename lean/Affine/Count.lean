import Affine.Pattern

namespace GirFive.Pattern

variable {F : Type} [Field F] [Finite F] (P : GirFive.Pattern F)

private abbrev Directed := {e : P.Vertex × P.Vertex // P.Step e.1 e.2}

private def labelEquiv : ((P.roots × F) ⊕ P.arcs) × F ≃ Directed P where
  toFun e := match e with
    | ⟨.inl ⟨a, x⟩, b⟩ =>
      ⟨⟨⟨.inl a, b⟩, ⟨.inr x, b + a.val * x⟩⟩, by simp [Step]⟩
    | ⟨.inr a, b⟩ =>
      ⟨⟨⟨.inr a.val.1, b⟩, ⟨.inr a.val.2, b + P.left a.val.1 * a.val.2⟩⟩,
        by simp [Step, a.property]⟩
  invFun e := by
    rcases e with ⟨⟨⟨a | x, b⟩, ⟨c | y, d⟩⟩, h⟩ <;> simp only [Step] at h
    · exact ⟨.inl ⟨a, y⟩, b⟩
    · exact ⟨.inr ⟨(x,y), h.1⟩, b⟩
  left_inv e := by
    rcases e with ⟨⟨a, x⟩ | a, b⟩ <;> rfl
  right_inv e := by
    rcases e with ⟨⟨⟨a | x, b⟩, ⟨c | y, d⟩⟩, h⟩ <;> simp only [Step] at h
    · have hd : d = b + a.val * y := by linear_combination h
      subst d
      rfl
    · have hd : d = b + P.left x * y := by linear_combination h.2
      subst d
      rfl

private def edgeMap (e : Directed P) : P.graph.edgeSet :=
  ⟨s(e.val.1, e.val.2), (SimpleGraph.mem_edgeSet P.graph).2 (Or.inl e.property)⟩

private noncomputable def edgeEquiv : Directed P ≃ P.graph.edgeSet :=
  Equiv.ofBijective (edgeMap P) (by
    constructor
    · intro e f h
      have he : s(e.val.1, e.val.2) = s(f.val.1, f.val.2) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp he with hsame | hswap
      · apply Subtype.ext
        exact Prod.ext hsame.1 hsame.2
      · have hr : P.Step e.val.2 e.val.1 := by
          simpa only [hswap.1, hswap.2] using f.property
        exact False.elim (P.step_asymm e.property hr)
    · intro e
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hadj := (SimpleGraph.mem_edgeSet P.graph).mp he
        rcases hadj with h | h
        · exact ⟨⟨(u,v), h⟩, rfl⟩
        · refine ⟨⟨(v,u), h⟩, ?_⟩
          apply Subtype.ext
          exact Sym2.eq_swap)

theorem card_vertex : Nat.card P.Vertex = (Nat.card P.roots + Nat.card F) * Nat.card F := by
  change Nat.card ((P.roots ⊕ F) × F) = _
  rw [Nat.card_prod, Nat.card_sum]

theorem card_edges : Nat.card P.graph.edgeSet =
    (Nat.card P.roots * Nat.card F + Nat.card P.arcs) * Nat.card F := by
  rw [← Nat.card_congr (edgeEquiv P), ← Nat.card_congr (labelEquiv P)]
  rw [Nat.card_prod, Nat.card_sum, Nat.card_prod]

end GirFive.Pattern

import Affine.Construction
import Affine.Count
import Affine.Fields
import Affine.CodeCount
import Affine.Girth

/-! An explicit infinite family with an exact squared edge ratio. -/

namespace GirFive

namespace Labels

variable {F K : Type} [Field F] [Field K] [CharP K 13] [Finite F] (L : Labels F K)

theorem counts (t : ℕ) (ht : Nat.card F = 169 * t) :
    Nat.card L.pattern.Vertex = 55601 * t ^ 2 ∧
    Nat.card L.pattern.graph.edgeSet = 4640740 * t ^ 3 := by
  have hr : Nat.card L.pattern.roots = 160 * t := by
    change Nat.card L.roots = _
    have h := L.card_roots
    rw [ht] at h
    omega
  have ha : Nat.card L.pattern.arcs = 420 * t ^ 2 := by
    change Nat.card (Set.range L.encode) = _
    rw [← Nat.card_congr (Equiv.ofInjective L.encode L.encode_injective)]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 169^2 by decide)
    rw [L.card_code, ht]
    ring
  rw [Pattern.card_vertex, Pattern.card_edges, hr, ha, ht]
  constructor <;> ring

end Labels

/-- Each nonnegative index gives a finite graph, including the first one. -/
theorem family (h : ℕ) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ ShortFree G ∧
      Nat.card V = 55601 * (169 ^ h) ^ 2 ∧
      Nat.card G.edgeSet = 4640740 * (169 ^ h) ^ 3 := by
  let L := fieldLabels h
  refine ⟨L.pattern.Vertex, L.pattern.graph, inferInstance, L.pattern.shortFree, ?_⟩
  exact L.counts _ (by rw [labelExtension_card, pow_succ'])

/-- The edge ratio is the same for arbitrarily large graphs. -/
theorem arbitrarily_large (N : ℕ) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ ShortFree G ∧ N < Nat.card V ∧
      6018307841 * 8 * Nat.card G.edgeSet ^ 2 = 6032412800 * Nat.card V ^ 3 := by
  obtain ⟨V, G, hfin, hg, hv, he⟩ := family N
  refine ⟨V, G, hfin, hg, ?_, ?_⟩
  · rw [hv]
    have ht : N < 169 ^ N := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide) N)
    nlinarith
  · rw [hv, he]
    ring

theorem improves :
    6032412800 * 175^2 * 67^3 > 6018307841 * 164^2 * 70^3 ∧
    6032412800 * 1000000^2 > 6018307841 * 1001171^2 := by
  decide

end GirFive

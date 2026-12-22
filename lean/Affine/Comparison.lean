import Affine.Family
import Affine.Bipartite

namespace GirFive

private theorem approx {n b t : ℕ} (hn : 8*t^2 ≤ n)
    (hb : 8*b^2 ≤ n^3+8*n*b) : 8*t^2*b^2 ≤ (t+1)^2*n^3 := by
  have hl : 8*t^2*n^2 ≤ n^3 := by nlinarith [Nat.mul_le_mul_right (n^2) hn]
  rcases le_total b n with h|h
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
      (hl.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
  have hx : 8*x^2 ≤ n^3 := by nlinarith
  have hu : (t+1)*(8*t*x^2+8*t^2*n^2) ≤ (t+1)^2*n^3 := by
    have hsum : 8*t*x^2+8*t^2*n^2 ≤ (t+1)*n^3 := by
      nlinarith only [Nat.mul_le_mul_left t hx,hl]
    simpa only [pow_two, mul_assoc] using Nat.mul_le_mul_left (t+1) hsum
  apply le_trans _ hu
  zify
  have hz := mul_nonneg (show 0 ≤ (t:ℤ) by positivity) (sq_nonneg ((x:ℤ)-t*n))
  nlinarith only [hz]

/-- A finite-quantifier form of the lower bound on the limit superior.
The comparison is with every two-colourable graph of the very same order
in which any two different vertices have at most one common neighbour. -/
theorem comparison (N t : ℕ) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ ShortFree G ∧ N < Nat.card V ∧
      ∀ (W : Type) [Finite W] (H : SimpleGraph W), Nat.card W = Nat.card V →
        H.Colorable 2 →
        (∀ x y u v, x ≠ y → H.Adj x u → H.Adj y u → H.Adj x v → H.Adj y v → u=v) →
        (t+1)^2 * 6018307841 * Nat.card G.edgeSet^2 ≥
          6032412800 * t^2 * Nat.card H.edgeSet^2 := by
  obtain ⟨V,G,hfin,hg,hv,he⟩ := arbitrarily_large (N+8*t^2)
  refine ⟨V,G,hfin,hg,by omega,?_⟩
  intro W hw H hcard hc hq
  have hb := bipartite_bound H hc hq
  rw [hcard] at hb
  have hf := approx (t:=t) (by omega) hb
  nlinarith only [Nat.mul_le_mul_left 6032412800 hf,
    congrArg (fun a : ℕ => (t+1)^2 * a) he]

end GirFive


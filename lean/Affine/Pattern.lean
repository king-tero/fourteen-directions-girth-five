import Mathlib

/-! Incidence matchings and a directed bipartite graph of extra matchings. -/

namespace GirFive

structure Pattern (F : Type) [Field F] where
  roots : Set F
  arcs : Set (F × F)
  left : F → F
  right : F → F
  zero_mem : 0 ∈ roots
  no_chain : ∀ {x y z}, (x, y) ∈ arcs → (y, z) ∈ arcs → False
  left_out : ∀ {x y}, (x, y) ∈ arcs → left x ∉ roots
  right_out : ∀ {x y}, (x, y) ∈ arcs → -right y ∉ roots
  compatible : ∀ {x y}, (x, y) ∈ arcs → left x * y = right y * x
  triangle : ∀ {x y a}, (x, y) ∈ arcs → a ∈ roots → left x * y ≠ a * (y - x)

namespace Pattern

variable {F : Type} [Field F] (P : Pattern F)

/-- The first summand is for roots, the second for all leaf columns. -/
abbrev Vertex := (P.roots ⊕ F) × F

def Step (u v : P.Vertex) : Prop :=
  match u.1, v.1 with
  | .inl a, .inr x => v.2 - u.2 = a.val * x
  | .inr x, .inr y => (x,y) ∈ P.arcs ∧ v.2 - u.2 = P.left x * y
  | _, _ => False

theorem step_asymm {u v : P.Vertex} (h : P.Step u v) : ¬ P.Step v u := by
  rcases u with ⟨a|x,u⟩ <;> rcases v with ⟨b|y,v⟩ <;> simp only [Step] at *
  · simp
  · exact fun h' => P.no_chain h.1 h'.1

def graph : SimpleGraph P.Vertex where
  Adj u v := P.Step u v ∨ P.Step v u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ => fun h => h.elim (fun t => P.step_asymm t t) (fun t => P.step_asymm t t)⟩

end Pattern

def ShortFree {V : Type} (G : SimpleGraph V) : Prop :=
  (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) ∧
  (∀ x y u v, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v)

end GirFive

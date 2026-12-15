import Mathlib

def wishpool_target_prop : Prop :=
  let vertices := Bool ⊕ (Fin 11 ⊕ Fin 11)
  let doubleStar : SimpleGraph vertices :=
    { Adj := fun u v =>
        match u, v with
        | .inl b, .inl d => b ≠ d
        | .inl b, .inr (.inl _) | .inr (.inl _), .inl b => b = false
        | .inl b, .inr (.inr _) | .inr (.inr _), .inl b => b = true
        | .inr _, .inr _ => False
      symm := ⟨by
        intro u v
        rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
        all_goals first | exact Ne.symm | exact id⟩
      loopless := ⟨by rintro (b | (i | i)) <;> simp⟩ }
  ∀ color : SimpleGraph.TopEdgeLabeling (Fin 24) (Fin 3),
    ∃ (omitted : Fin 3) (copy : vertices ≃ Fin 24),
      doubleStar.map copy.toEmbedding ≤ (color.labelGraph omitted)ᶜ

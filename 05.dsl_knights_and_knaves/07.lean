have contraposition (P Q : Prop) : (P → Q) ↔ (¬Q → ¬P)
· have h (P Q : Prop) : (P → Q) → (¬Q → ¬P)
  · intro h1 h2 h3
    exact (h2 (h1 h3))
  constructor
  · exact h P Q
  · have hh := h (¬Q) (¬P)
    rw [not_not, not_not] at hh
    exact hh

have h : A.isKnight ↔ B.isKnight
· constructor
  · intro h
    exact knight_said stA h
  · have h : ¬A.isKnight → ¬B.isKnight
    · intro h
      exact notknight_said stA h
    rw [contraposition] at h
    rw [not_not, not_not] at h
    exact h

have hB : isKnave B
· have h : ¬¬(isKnight A ↔ isKnight B)
  · rw [not_not]
    exact h
  exact said_knave stB h

have hA : isKnave A
· rw [← not_iff_not] at h
  knight_to_knave at h
  exact h.mpr hB

exact ⟨hA, hB⟩

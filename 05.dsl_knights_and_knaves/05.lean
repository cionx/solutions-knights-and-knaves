have hA : isKnight A
· by_contra h1
  knight_to_knave at h1
  have h2 := knave_said stA h1
  rw [not_or] at h2
  have h3 := h2.left
  contradiction

have hB : isKnight B
· have h1 := knight_said stA hA
  cases h1
  · exact False.elim (not_isKnight_and_isKnave hA h)
  · exact h

exact ⟨hA, hB⟩

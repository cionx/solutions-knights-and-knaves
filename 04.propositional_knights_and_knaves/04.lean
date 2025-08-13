have hG := stG
rw [stA] at hG
simp at hG
have hA := stA.mpr hG
have hX := stG2.mp hG
exact ⟨hA, hG, hX⟩

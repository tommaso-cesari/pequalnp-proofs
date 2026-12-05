import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161204 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18396358957649952512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 3]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]

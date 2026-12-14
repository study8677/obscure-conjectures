import CutResidual1155
namespace Recovery1155
structure PackedRow where
  d : Nat
  row : List Cut
  residuals : List Residual
  good : rowCandidates d row=residuals
instance : Inhabited PackedRow := ⟨⟨0,[],[],rfl⟩⟩
end Recovery1155

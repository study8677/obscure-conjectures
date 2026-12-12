import SelfTransport
import FiniteRelations

namespace A238822Even.FiniteRelations

open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

theorem self_root_necessity (d shift a b c : Nat) (hd : d=1∨d=5) (hs : shift<2)
    (aB : a<6*d) (bB : b<6*d) (cB : c<6*d)
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hz : sumR (pairTriple (6*d) shift a b c) (fun j => x^j)=0) :
    explained (6*d) shift (pairTriple (6*d) shift a b c)=true := by
  rcases hd with rfl|rfl
  · exact transfer_self_necessity 1 shift a b c (Or.inl rfl) table6
      (fun j h=>table6_correct ⟨j,h⟩) aB bB cB
      (self6_necessity ⟨shift,hs⟩ ⟨a,aB⟩ ⟨b,bB⟩ ⟨c,cB⟩) x hx hInt dom hz
  · have h := rows30 ⟨a,aB⟩ ⟨b,bB⟩ ⟨c,cB⟩
    have cert : selfImp table30 30 shift a b c=true := by
      rcases (show shift=0∨shift=1 by omega) with rfl|rfl
      · exact h.1
      · exact h.2.1
    exact transfer_self_necessity 5 shift a b c (Or.inr rfl) table30
      (fun j h=>table30_correct ⟨j,h⟩) aB bB cB cert x hx hInt dom hz

end A238822Even.FiniteRelations

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"

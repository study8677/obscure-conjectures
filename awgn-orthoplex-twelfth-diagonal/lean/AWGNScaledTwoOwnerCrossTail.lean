import AWGNTwoOwnerExternalCross
import AWGNRetunedCompanionOwnScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (mul_nonneg mul_pos le_of_lt div_mul_cancel)

theorem scaled_two_owner_external_cross_tail {q r d : Nat}
    (U P : Nat→Fin d→R) (Y : Nat→Fin q→Fin d→R)
    (β : Nat→Fin q→R) (b0 : ∀ t i,0≤β t i) (b1 : ∀ t,finSum (β t)=1)
    (W : Nat→Fin r→Fin d→R) (c : Nat→Fin r→R) (o : Fin r→Fin q)
    (K L : R) (a s D B : Nat→R)
    (a0 : ∀ t,0≤a t) (sp : ∀ t,0<s t) (D0 : ∀ t,0≤D t) (B0 : ∀ t,0≤B t)
    (aL : RealConverges a 0) (DL : RealConverges D L) (BL : RealConverges B 0)
    (cap : ∀ t i,dot (U t) (Y t i)≤K)
    (err : ∀ t i,realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤a t*(K-dot (U t) (Y t i)))
    (ax : ∀ t i,realAbs (dot (P t) (W t i))≤(s t*D t)*(K-dot (U t) (Y t (o i))))
    (co : ∀ t i,s t*realAbs (c t i)≤B t*β t (o i)) :
    let V := fun t=>coordinates (Y t) (β t)
    let Q := fun t j=>V t j-coordinates (W t) (c t) j
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K := by
  intro V Q
  let C := fun t=>B t/(s t*s t)
  have sp' t : 0<s t*s t := mul_pos (sp t) (sp t)
  have C0 t : 0≤C t := by
    have H := mul_nonneg (B0 t) (le_of_lt (inverse_positive_of_positive _ (sp' t)))
    dsimp [C]
    grind only
  have EC t : C t*(s t*s t)=B t := div_mul_cancel (show s t*s t≠0 by have H:=sp' t;grind only)
  have CL : RealConverges (fun t=>s t*s t*C t) 0 := by
    have E : (fun t=>s t*s t*C t)=B := funext (fun t=>by have H:=EC t;grind only)
    rwa [E]
  have mc t i : realAbs (c t i)≤s t*C t*β t (o i) := by
    apply positive_scale_le_cancel (sp t)
    have H:=EC t
    have J:=co t i
    grind only
  exact two_owner_external_cross_tail U P Y β b0 b1 W c o K L a s D C a0 (fun t=>le_of_lt (sp t)) D0 C0 aL DL CL cap err ax mc

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"

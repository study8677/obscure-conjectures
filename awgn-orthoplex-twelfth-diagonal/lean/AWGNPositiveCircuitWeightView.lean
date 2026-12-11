import AWGNFinitePositiveCircuitReindex
import AWGNRegularSupportWeightExtension
import AWGNPhysicalPairSingletonOwnerUnion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

theorem positive_circuit_weight_view {a n d : Nat}
    (V : Fin n→Fin d→R) (I : Fin (a+1)→Fin n) (Ii : Function.Injective I)
    (c : Fin (a+1)→R) (cp : ∀ i,0<c i)
    (cz : coordinates (fun i=>V (I i)) c=(fun _=>0))
    (bas : ∀ i,CoordinateIndependent (fun j=>V (I (omitFamilyIndex i j))))
    (ort : ∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) :
    let w := extendRegularWeight I c
    (∀ i,0≤w i) ∧ coordinates V w=(fun _=>0) ∧
    (∀ j,(0<w j) ↔ ∃ i,I i=j) ∧
    (∀ j k,0<w j→w k=0→dot (V j) (V k)=0) ∧
    (∀ {b : Nat} (p : Fin b→Fin n),Function.Injective p→(∀ i,0<w (p i))→
      ∀ j,0<w j→(∀ i,p i≠j)→CoordinateIndependent (fun i=>V (p i))) := by
  intro w
  classical
  have H j : (0<w j) ↔ ∃ i,I i=j := by
    constructor
    · intro p
      apply Classical.byContradiction
      intro h
      have eq : w j=0 := extend_regular_weight_at_inactive I c j (fun i e=>h ⟨i,e⟩)
      rw [eq] at p
      grind only
    · intro h
      obtain ⟨i,rfl⟩ := h
      change 0<extendRegularWeight I c (I i)
      rw [extend_regular_weight_at_active I Ii c]
      exact cp i
  refine ⟨?_,(extend_regular_weight_coordinates I c V).trans cz,H,?_,?_⟩
  · intro j
    by_cases e : ∃ i,I i=j
    · exact AwgnFieldToolkit.le_of_lt ((H j).2 e)
    · have eq : w j=0 := extend_regular_weight_at_inactive I c j (fun i q=>e ⟨i,q⟩)
      rw [eq]
      exact AwgnFieldToolkit.le_refl
  · intro j k jp kz
    obtain ⟨i,rfl⟩ := (H j).1 jp
    have out l : I l≠k := by
      intro eq
      have p := (H k).2 ⟨l,eq⟩
      rw [kz] at p
      grind only
    exact ort k out i
  · intro b p pi pp j jp avoid
    obtain ⟨k,kr⟩ := (H j).1 jp
    let back := fun l=>Classical.choose ((H (p l)).1 (pp l))
    have eq l : I (back l)=p l := Classical.choose_spec ((H (p l)).1 (pp l))
    have ne l : back l≠k := fun h=>avoid l ((eq l).symm.trans ((congrArg I h).trans kr))
    let u l := Classical.choose ((omitFamilyIndex_covers k (back l)).resolve_left (ne l))
    have ue l : back l=omitFamilyIndex k (u l) :=
      Classical.choose_spec ((omitFamilyIndex_covers k (back l)).resolve_left (ne l))
    have ui : Function.Injective u := by
      intro v w h
      apply pi
      rw [←eq v,←eq w,ue v,ue w,h]
    have e : (fun l=>V (p l))=(fun l=>V (I (omitFamilyIndex k (u l)))) := by
      funext l
      rw [←ue,eq]
    rw [e]
    exact independent_injective_owner_subframe _ (bas k) u (fun _ _ h=>ui h)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"

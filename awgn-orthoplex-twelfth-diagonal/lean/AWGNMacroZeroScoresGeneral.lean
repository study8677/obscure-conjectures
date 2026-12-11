import AWGNBoundedMacroAllScoresEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates dot dot_comm finSum OriginData IndexedRank orthogBlocks)

theorem actual_macro_zero_scores_lower_general {m d k h : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin (h+1)→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (γ : Nat→Fin (h+1)→R) (γ0 : ∀ t i,0≤γ t i) (γ1 : ∀ t,finSum (γ t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    (∀ i j,RealConverges (fun t=>Z t (F i) j) 0) →
    (∀ i,RealConverges (fun t=>dot (U t) (Z t (F i))) 0) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z U F0 UF
  apply bounded_macro_all_scores_energy C full reg ho X hX T A F am fm r ra rf γ γ0 γ1 φ φ0 φ1
  refine ⟨fun _ _=>0,fun _ _=>AwgnFieldToolkit.le_refl,?_⟩
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · exact fun h=>False.elim (h rfl)
  · exact fun _=>UF j
  · intro _
    have E : (fun t=>dot (Z t (F i)) (U t))=(fun t=>dot (U t) (Z t (F i))) := by funext t;rw [dot_comm]
    have H := UF i
    rwa [←E] at H
  · intro _
    have L := limit_dot _ _ _ _ (F0 i) (F0 j)
    rwa [AwgnFieldProjection.dot_zero_right] at L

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

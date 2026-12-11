import AWGNOneMacroInitialTerminalSevenResidual
import AWGNMixedDependentFamilySubtargetEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 10700000 in
theorem one_group_physical_subtarget_energySevenResidual {m n f a k : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin (a+1)→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (af : ∀ i j,A i≠F j) (ff : Function.Injective F)
    (θ : Nat→Fin (a+1)→R) (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    HasTargetDotEdges k (fun t=>Fin.cases (coordinates (fun i=>Z t (A i)) (θ t)) (fun i=>Z t (F i))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z E
  let sz : Fin (f+1)→Nat := Fin.cases a (fun _=>0)
  let src : (i : Fin (f+1))→Fin (sz i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (sz i+1)→CentroidBlock m) A (fun i _=>F i)
  let w : Nat→(i : Fin (f+1))→Fin (sz i+1)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (sz i+1)→R) (θ t) (fun _ _=>1)
  have dis i j : i≠j→∀ u v,src i u≠src j v := by
    refine Fin.cases (motive:=fun i=>i≠j→∀ u v,src i u≠src j v) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>(0:Fin (f+1))≠j→∀ u v,src 0 u≠src j v)
        (fun h=>False.elim (h rfl)) (fun j _ i _=>af i j) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u v,src i.succ u≠src j v)
        (fun _ _ k=>Ne.symm (af k i)) (fun j h _ _ eq=>h (congrArg Fin.succ (ff eq))) j
  have mem i : ∀ j,src i j∈centroidBlocks C :=
    Fin.cases (motive:=fun i=>∀ j,src i j∈centroidBlocks C) am (fun i _=>fm i) i
  obtain ⟨r,rr,_⟩ := disjoint_dependent_group_retraction sz (by omega) src
    (fun i : Fin 0=>Fin.elim0 i) dis (fun _ _ i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  have own i j : r (src i j)=i := by
    have h:=rr i j
    rwa [show Fin.castAdd 0 i=i from Fin.ext rfl] at h
  have wm t i : finSum (w t i)=1 := Fin.cases (motive:=fun i=>finSum (w t i)=1) (θ1 t)
    (fun _=>by
      change finSum (fun _ : Fin 1=>(1:R))=1
      simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]) i
  have w0 t i : ∀ j,0≤w t i j := Fin.cases (motive:=fun i=>∀ j,0≤w t i j) (θ0 t)
    (fun _ _=>by change (0:R)≤1;grind only) i
  have eq t i : coordinates (fun j=>Z t (src i j)) (w t i)=
      Fin.cases (coordinates (fun j=>Z t (A j)) (θ t)) (fun j=>Z t (F j)) i := by
    refine Fin.cases (motive:=fun i=>coordinates (fun j=>Z t (src i j)) (w t i)=
      Fin.cases (coordinates (fun j=>Z t (A j)) (θ t)) (fun j=>Z t (F j)) i) rfl ?_ i
    intro j
    funext l
    change finSum (fun _ : Fin 1=>(1:R)*Z t (F j) l)=Z t (F j) l
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
  apply target_dot_edges_physical_energy_dependent (fun i=>sz i+1) (fun i=>by omega) C full reg ho X hX T src r own mem w w0 wm φ φ0 φ1
  change HasTargetDotEdges k (fun t i=>coordinates (fun j=>Z t (src i j)) (w t i))
  simpa only [eq] using E

set_option maxHeartbeats 12000000 in
theorem one_macro_terminal_tangent_energySevenResidual {m n f a k : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin (a+1)→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (af : ∀ i j,A i≠F j) (ff : Function.Injective F)
    (θ : Nat→Fin (a+1)→R) (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x)
    (result : OneMacroTerminalSevenResidual (centroidBlocks C) (centroidCodeScaled X T) F k) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  rcases result with ⟨r⟩|⟨σ,ss,E⟩
  · obtain ⟨σ,ss,b,A,apos,am,FA,θ,θ0,θ1,E⟩ := r
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ apos)
    | succ b =>
      exact ⟨σ,ss,one_group_physical_subtarget_energySevenResidual C full reg ho (fun t=>X (σ t))
        (fun i j=>limit_along_strict_steps _ _ (hX i j) σ ss) (fun t=>T (σ t)) A F am fm
        (fun i j=>Ne.symm (FA j i)) ff θ θ0 θ1 φ φ0 φ1 E⟩
  · let M : Nat→Fin (f+1)→Fin (n+7)→R := fun t=>Fin.cases
      (coordinates (fun i=>centroidCodeScaled X T (σ t) (A i)) (θ (σ t)))
      (fun i=>centroidCodeScaled X T (σ t) (F i))
    have E' : HasTargetDotEdges k M := target_dot_edges_injective_lift M Fin.succ
      (fun i j h=>Fin.ext (Nat.succ.inj (congrArg Fin.val h))) E
    exact ⟨σ,ss,one_group_physical_subtarget_energySevenResidual C full reg ho (fun t=>X (σ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) σ ss) (fun t=>T (σ t)) A F am fm af ff
      (fun t=>θ (σ t)) (fun t=>θ0 _) (fun t=>θ1 _) φ φ0 φ1 E'⟩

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

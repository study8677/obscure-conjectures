import AWGNThreePairsOneRegularAllDivergentClosed
import AWGNMixedDependentFamilySubtargetEnergy
import AWGNTargetDotEdgesInjectiveLift

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem actual_three_pairs_one_regular_all_divergent_energy {m n f : Nat}
    {V : Fin m→Fin (n+5)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+5)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (s : Nat→R) (K : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+5)→R)
    (A : Fin 3→Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+5)→R)
    (ag : ∀ i j,A i j∈centroidBlocks C) (ai : ∀ i,Function.Injective (A i))
    (dg : D∈centroidBlocks C) (da : ∀ i j,D≠A i j)
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fg : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k) (df : ∀ i,D≠F i)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dp : 0<dot (v D) (v D))
    (l : Fin 3→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (DE0 : ∀ i,dot (v (A i 0)) (v D)=0)
    (EI : CoordinateIndependent (fun i=>v (A i 1))) (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (pairOr : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (P : ThreePairsOneRegularMultiMacroPacket (centroidBlocks C) ω v A F y (centroidCodeScaled X T) s K)
    (all : ∀ i,(P.pk i).weight=0)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  obtain ⟨r,t,k,rt,kr,kt,σ,ss,α,β,αp,αm,βp,βm,edges⟩ :=
    P.all_three_divergent_closed ag dis fg fi fd az l lp lz D dg dz dp da df EI DE all K0 sp ai ep DE0 pairOr
  let U : Fin 4→CentroidBlock m := Fin.addCases (m:=2) (n:=2) (motive:=fun _=>CentroidBlock m) (A r) (A t)
  let Vc := appendReservedOwner (A k) D
  have ug i : U i∈centroidBlocks C := Fin.addCases (m:=2) (n:=2) (motive:=fun i=>U i∈centroidBlocks C)
    (fun j=>by simpa only [U,Fin.addCases_left] using ag r j)
    (fun j=>by simpa only [U,Fin.addCases_right] using ag t j) i
  have vg i : Vc i∈centroidBlocks C := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>Vc i∈centroidBlocks C)
    (fun j=>by simpa only [Vc,append_reserved_owner_left] using ag k j)
    (fun _=>by simpa only [Vc,append_reserved_owner_right] using dg) i
  have udis E (er : ∀ j,E≠A r j) (et : ∀ j,E≠A t j) i : E≠U i :=
    Fin.addCases (m:=2) (n:=2) (motive:=fun i=>E≠U i)
      (fun j=>by simpa only [U,Fin.addCases_left] using er j)
      (fun j=>by simpa only [U,Fin.addCases_right] using et j) i
  have vdis E (ek : ∀ j,E≠A k j) (ed : E≠D) i : E≠Vc i :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun i=>E≠Vc i)
      (fun j=>by simpa only [Vc,append_reserved_owner_left] using ek j)
      (fun _=>by simpa only [Vc,append_reserved_owner_right] using ed) i
  have vU i j : Vc i≠U j := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>Vc i≠U j)
    (fun i=>by simpa only [Vc,append_reserved_owner_left] using udis _ (dis k r kr i) (dis k t kt i) j)
    (fun _=>by simpa only [Vc,append_reserved_owner_right] using udis _ (da r) (da t) j) i
  let raw : Nat→Fin ((1+f)+1)→Fin (n+5)→R := fun t=>Fin.cases
    (coordinates (fun i=>centroidCodeScaled X T (σ t) (U i)) (α t))
    (Fin.addCases (m:=1) (fun _=>coordinates (fun i=>centroidCodeScaled X T (σ t) (Vc i)) (β t))
      (fun i=>centroidCodeScaled X T (σ t) (F i)))
  let move : Fin ((1+f)+1)→Fin (2+f) := Fin.cases (Fin.castAdd f (0:Fin 2))
    (Fin.addCases (m:=1) (n:=f) (motive:=fun _=>Fin (2+f)) (fun _=>Fin.castAdd f (1:Fin 2)) (Fin.natAdd 2))
  let raw' : Nat→Fin (2+f)→Fin (n+5)→R := fun t=>Fin.addCases (m:=2)
    (Fin.cases (coordinates (fun i=>centroidCodeScaled X T (σ t) (U i)) (α t))
      (fun _ : Fin 1=>coordinates (fun i=>centroidCodeScaled X T (σ t) (Vc i)) (β t))) (fun i=>centroidCodeScaled X T (σ t) (F i))
  have see t i : raw' t (move i)=raw t i := by
    refine Fin.cases (motive:=fun i=>raw' t (move i)=raw t i) ?_ ?_ i
    · simp only [raw',raw,move,Fin.cases_zero,Fin.addCases_left]
    · intro i
      refine Fin.addCases (m:=1) (n:=f) (motive:=fun i=>raw' t (move i.succ)=raw t i.succ) ?_ ?_ i
      · intro i;simp only [raw',raw,move,Fin.cases_succ,Fin.addCases_left];rfl
      · intro i;simp only [raw',raw,move,Fin.cases_succ,Fin.addCases_right]
  have back : ∀ j : Fin (2+f),∃ i,move i=j := by
    intro j
    refine Fin.addCases (m:=2) (n:=f) (motive:=fun j=>∃ i,move i=j) ?_ ?_ j
    · intro j
      refine Fin.cases (motive:=fun j=>∃ i,move i=Fin.castAdd f j) ⟨0,rfl⟩ ?_ j
      intro j
      have h : j=(0:Fin 1) := Subsingleton.elim _ _
      rw [h]
      refine ⟨(Fin.castAdd f (0:Fin 1)).succ,?_⟩
      simp only [move,Fin.cases_succ,Fin.addCases_left]
      rfl
    · intro j
      exact ⟨(Fin.natAdd 1 j).succ,by simp only [move,Fin.cases_succ,Fin.addCases_right]⟩
  classical
  let back' := fun i=>Classical.choose (back i)
  have inv' i : move (back' i)=i := Classical.choose_spec (back i)
  have backI : Function.Injective back' := fun i j h=>by
    have H := congrArg move h
    simpa only [inv'] using H
  have lift := target_dot_edges_injective_lift (k:=2+f) raw back' backI
  have He : HasTargetDotEdges (2+f) raw := by
    apply lift
    have E : (fun t i=>raw t (back' i))=raw' := by
      funext t i
      rw [←see,inv']
    rw [E]
    exact edges
  have lower := mixed_first_dependent_simplex_subtarget_energy (target:=2+f) (fun _ : Fin 1=>2) C full reg ho
    (fun t=>X (σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) σ ss) (fun t=>T (σ t))
    U (fun _=>Vc) F ug (fun _=>vg) fg (fun j _ i=>Ne.symm (vU i j))
    (fun j i=>Ne.symm (udis _ (fd i r) (fd i t) j)) (fun _ j i=>Ne.symm (vdis _ (fd i k) (Ne.symm (df i)) j))
    (fun i j ne=>False.elim (ne (Subsingleton.elim i j))) fi α (fun t _=>β t)
    (fun t i=>le_of_lt (αp t i)) αm (fun t _ i=>le_of_lt (βp t i)) (fun t _=>βm t) φ φ0 φ1 He
  exact ⟨σ,ss,lower⟩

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

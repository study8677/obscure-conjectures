import AWGNDependentFamilyEnergyFive
import AWGNDependentCompactLineAtMostOneEnergy
import AWGNWeightedSpanningHeavyFamilyFour

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 6500000 in
theorem dependent_family_compact_line_short_energy {m d f k target : Nat} (b : Fin k→Nat)
    (sz : k+f=target+1) (pos : 0<target)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (B : (i : Fin k)→Fin (b i+1)→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (bm : ∀ i j,B i j∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (bf : ∀ i j l,B i j≠F l)
    (bb : ∀ i j,i≠j→∀ a b,B i a≠B j b) (ff : Function.Injective F)
    (β : Nat→(i : Fin k)→Fin (b i+1)→R)
    (β0 : ∀ t i j,0≤β t i j) (β1 : ∀ t i,finSum (β t i)=1)
    (K s : R) (s0 : 0≤s) (u : Fin (k+f)→R)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let M : Nat→Fin (k+f)→Fin d→R := fun t=>Fin.addCases
      (fun i=>coordinates (fun j=>Z t (B i j)) (β t i)) (fun i=>Z t (F i))
    (∀ i j,i≠j→∀ t,dot (M t i) (M t j)≤K) →
    ((∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (s*u i*u j)) ∨
     (∃ b,∀ i j,i≠b→j≠b→i≠j→∃ h:R,0≤h ∧ RealConverges (fun t=>dot (M t i) (M t j)) h)) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((target:R)*(target:R)-(target:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z M cap route
  have k0 : 0<k+f := by omega
  let tailSize : Fin (k+f)→Nat := Fin.addCases b (fun _=>0)
  let tb : (i : Fin (k+f))→Fin (tailSize i+1)→CentroidBlock m :=
    Fin.addCases (motive:=fun i=>Fin (tailSize i+1)→CentroidBlock m)
      (fun i j=>B i (Fin.cast (by simp only [tailSize,Fin.addCases_left]) j))
      (fun i _=>F i)
  let tw : Nat→(i : Fin (k+f))→Fin (tailSize i+1)→R := fun t=>
    Fin.addCases (motive:=fun i=>Fin (tailSize i+1)→R)
      (fun i j=>β t i (Fin.cast (by simp only [tailSize,Fin.addCases_left]) j))
      (fun _ _=>1)
  have tbB i j : tb (Fin.castAdd f i) j=B i (Fin.cast (by simp only [tailSize,Fin.addCases_left]) j) := by
    simp only [tb,Fin.addCases_left]
  have tbF i j : tb (Fin.natAdd k i) j=F i := by simp only [tb,Fin.addCases_right]
  have twB t i j : tw t (Fin.castAdd f i) j=β t i (Fin.cast (by simp only [tailSize,Fin.addCases_left]) j) := by
    simp only [tw,Fin.addCases_left]
  have twF t i j : tw t (Fin.natAdd k i) j=1 := by simp only [tw,Fin.addCases_right]
  have tf i : tailSize (Fin.natAdd k i)=0 := by simp only [tailSize,Fin.addCases_right]
  have tbmem i : ∀ j,tb i j∈centroidBlocks C := by
    refine Fin.addCases (motive:=fun i=>∀ j,tb i j∈centroidBlocks C) ?_ ?_ i
    · intro i j;rw [tbB];exact bm i _
    · intro i j;rw [tbF];exact fm i
  have td i j (ne : i≠j) : ∀ u v,tb i u≠tb j v := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→∀ u v,tb i u≠tb j v) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.castAdd f i≠j→∀ u v,tb (Fin.castAdd f i) u≠tb j v) ?_ ?_ j
      · intro j ne u v;rw [tbB,tbB];exact bb i j (fun e=>ne (congrArg (Fin.castAdd f) e)) _ _
      · intro j ne u v;rw [tbB,tbF];exact bf i _ j
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.natAdd k i≠j→∀ u v,tb (Fin.natAdd k i) u≠tb j v) ?_ ?_ j
      · intro j ne u v;rw [tbF,tbB];exact Ne.symm (bf j _ i)
      · intro j ne u v;rw [tbF,tbF];exact fun e=>ne (congrArg (Fin.natAdd k) (ff e))
  obtain ⟨r,r0,_⟩ := disjoint_dependent_group_retraction tailSize k0 tb
    (fun i : Fin 0=>Fin.elim0 i) td (fun _ _ i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  have rr i j : r (tb i j)=i := by
    have h:=r0 i j
    rwa [show Fin.castAdd 0 i=i from Fin.ext rfl] at h
  have tw0 t i : ∀ j,0≤tw t i j := by
    refine Fin.addCases (motive:=fun i=>∀ j,0≤tw t i j) ?_ ?_ i
    · intro i j;rw [twB];exact β0 t i _
    · intro i j;rw [twF];grind only
  have tw1 t i : finSum (tw t i)=1 := by
    refine Fin.addCases (motive:=fun i=>finSum (tw t i)=1) ?_ ?_ i
    · intro i
      let e : tailSize (Fin.castAdd f i)+1=b i+1 := by simp only [tailSize,Fin.addCases_left]
      have H : tw t (Fin.castAdd f i)=(fun j=>β t i (Fin.cast e j)) := funext (twB t i)
      rw [H,cast_fin_sum];exact β1 t i
    · intro i
      have WtEq : tw t (Fin.natAdd k i)=(fun _=>1) := funext (twF t i)
      rw [WtEq]
      let e : tailSize (Fin.natAdd k i)+1=1 := by simp only [tf]
      exact (cast_fin_sum e (fun _ : Fin 1=>(1:R))).trans (by
        simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero])

  have tailEq t i : coordinates (fun j=>Z t (tb i j)) (tw t i)=
      Fin.addCases (fun i=>coordinates (fun j=>Z t (B i j)) (β t i)) (fun i=>Z t (F i)) i := by
    refine Fin.addCases (motive:=fun i=>coordinates (fun j=>Z t (tb i j)) (tw t i)=
      Fin.addCases (fun i=>coordinates (fun j=>Z t (B i j)) (β t i)) (fun i=>Z t (F i)) i) ?_ ?_ i
    · intro i
      rw [Fin.addCases_left]
      funext l
      let e : tailSize (Fin.castAdd f i)+1=b i+1 := by simp only [tailSize,Fin.addCases_left]
      let x := fun j=>β t i j*Z t (B i j) l
      have H : (fun j=>tw t (Fin.castAdd f i) j*Z t (tb (Fin.castAdd f i) j) l)=(fun j=>x (Fin.cast e j)) := by
        funext j;rw [twB,tbB]
      change finSum _=finSum x
      rw [H,cast_fin_sum]
    · intro i
      rw [Fin.addCases_right]
      funext l
      let e : tailSize (Fin.natAdd k i)+1=1 := by simp only [tf]
      let x := fun _ : Fin 1=>Z t (F i) l
      have H : (fun j=>tw t (Fin.natAdd k i) j*Z t (tb (Fin.natAdd k i) j) l)=(fun j=>x (Fin.cast e j)) := by
        funext j;rw [twF,tbF,Lean.Grind.Semiring.one_mul]
      change finSum _=_
      rw [H,cast_fin_sum,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  apply compact_line_at_most_one_divergence_energy_dependent (fun i=>tailSize i+1) (fun i=>by omega)
    sz pos C full reg ho X hX T tb r rr tbmem tw tw0 tw1 K s s0 u φ φ0 φ1
  · simpa only [tailEq, M, Z] using cap
  · simpa only [tailEq, M, Z] using route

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

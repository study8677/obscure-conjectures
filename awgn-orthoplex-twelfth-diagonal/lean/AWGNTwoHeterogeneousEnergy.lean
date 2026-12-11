import AWGNDependentFamilyEnergyFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 7500000 in
theorem two_heterogeneous_target_energy {m d f a b : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin (2+a)→CentroidBlock m) (B : Fin (2+b)→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i,A i∈centroidBlocks C) (bg : ∀ i,B i∈centroidBlocks C) (fg : ∀ i,F i∈centroidBlocks C)
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fi : Function.Injective F)
    (α : Nat→Fin (2+a)→R) (β : Nat→Fin (2+b)→R)
    (a0 : ∀ t i,0≤α t i) (b0 : ∀ t i,0≤β t i)
    (a1 : ∀ t,finSum (α t)=1) (b1 : ∀ t,finSum (β t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    HasTargetDotEdges (2+f) (fun t=>Fin.addCases (m:=2)
      (Fin.cases (coordinates (fun i=>Z t (A i)) (α t))
        (fun _ : Fin 1=>coordinates (fun i=>Z t (B i)) (β t))) (fun i=>Z t (F i))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z E
  let sz : Fin 2→Nat := Fin.cases (a+1) (fun _=>b+1)
  let ea : (a+1)+1=2+a := by omega
  let eb : (b+1)+1=2+b := by omega
  let S : (i : Fin 2)→Fin (sz i+1)→CentroidBlock m := Fin.cases
    (motive:=fun i=>Fin (sz i+1)→CentroidBlock m) (fun j=>A (Fin.cast ea j)) (fun _ j=>B (Fin.cast eb j))
  let w : Nat→(i : Fin 2)→Fin (sz i+1)→R := fun t=>Fin.cases
    (motive:=fun i=>Fin (sz i+1)→R) (fun j=>α t (Fin.cast ea j)) (fun _ j=>β t (Fin.cast eb j))
  have sg i : ∀ j,S i j∈centroidBlocks C := Fin.cases (motive:=fun i=>∀ j,S i j∈centroidBlocks C)
    (fun j=>ag _) (fun _ j=>bg _) i
  have sf i l : ∀ j,S i j≠F l := Fin.cases (motive:=fun i=>∀ j,S i j≠F l)
    (fun j=>Ne.symm (fa l _)) (fun _ j=>Ne.symm (fb l _)) i
  have dis i j : i≠j→∀ x y,S i x≠S j y := by
    refine Fin.cases (motive:=fun i=>i≠j→∀ x y,S i x≠S j y) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>(0:Fin 2)≠j→∀ x y,S 0 x≠S j y)
        (fun h=>False.elim (h rfl)) (fun _ _ x y=>Ne.symm (ba _ _)) j
    · intro l
      refine Fin.cases (motive:=fun j=>l.succ≠j→∀ x y,S l.succ x≠S j y) (fun _ _ _=>ba _ _) ?_ j
      intro j h
      exact False.elim (h (congrArg Fin.succ (Subsingleton.elim l j)))
  have w0 t i : ∀ j,0≤w t i j := Fin.cases (motive:=fun i=>∀ j,0≤w t i j)
    (fun j=>a0 t _) (fun _ j=>b0 t _) i
  have w1 t i : finSum (w t i)=1 := Fin.cases (motive:=fun i=>finSum (w t i)=1)
    ((cast_fin_sum ea (α t)).trans (a1 t)) (fun _=>(cast_fin_sum eb (β t)).trans (b1 t)) i
  have eq t i : coordinates (fun j=>Z t (S i j)) (w t i)=
      Fin.cases (coordinates (fun j=>Z t (A j)) (α t))
        (fun _ : Fin 1=>coordinates (fun j=>Z t (B j)) (β t)) i := by
    refine Fin.cases (motive:=fun i=>coordinates (fun j=>Z t (S i j)) (w t i)=
      Fin.cases (coordinates (fun j=>Z t (A j)) (α t))
        (fun _ : Fin 1=>coordinates (fun j=>Z t (B j)) (β t)) i) ?_ ?_ i
    · funext l
      exact cast_fin_sum ea (fun j=>α t j*Z t (A j) l)
    · intro r
      funext l
      exact cast_fin_sum eb (fun j=>β t j*Z t (B j) l)
  exact dependent_family_target_dot_edges_energy sz (by omega) C full reg ho X hX T S F sg fg
    (fun i j l=>sf i l j) dis fi w w0 w1 φ φ0 φ1 (by
      change HasTargetDotEdges (2+f) (fun t=>Fin.addCases (m:=2)
        (fun i=>coordinates (fun j=>Z t (S i j)) (w t i)) (fun i=>Z t (F i)))
      simpa only [eq] using E)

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

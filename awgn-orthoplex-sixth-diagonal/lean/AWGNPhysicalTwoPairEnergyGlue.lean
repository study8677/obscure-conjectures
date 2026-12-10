import AWGNTwoPairGroupIndices
import AWGNWeightedSpanningHeavyFamily
import AWGNOneDivergentPairSingletonPhysical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 3500000 in
theorem two_pair_raw_mean_energy {m d f : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i,A i∈centroidBlocks C) (bg : ∀ i,B i∈centroidBlocks C) (fg : ∀ i,F i∈centroidBlocks C)
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fi : ∀ i j,F i=F j→i=j)
    (α β : Nat→Fin 2→R) (α0 : ∀ t i,0≤α t i) (β0 : ∀ t i,0≤β t i)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let U : Nat→Option (Option (Fin f))→Fin d→R := fun t=>fun
      | none=>coordinates (fun j=>Z t (A j)) (α t)
      | some none=>coordinates (fun j=>Z t (B j)) (β t)
      | some (some i)=>Z t (F i)
    (∀ i j,i≠j→∃ h,0≤h ∧ RealConverges (fun t=>dot (U t i) (U t j)) h) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((2+f:Nat):R)*((2+f:Nat):R)-((2+f:Nat):R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z U limits
  let a : Fin 2→Nat := fun _=>1
  let D : (i : Fin 2)→Fin (a i+1)→CentroidBlock m := Fin.cases A (fun _ : Fin 1=>B)
  let w : Nat→(i : Fin 2)→Fin (a i+1)→R := fun t=>Fin.cases (α t) (fun _ : Fin 1=>β t)
  have dg i j : D i j∈centroidBlocks C := Fin.cases ag (fun _=>bg) i j
  have df i j k : D i j≠F k := Fin.cases (fun j=>Ne.symm (fa k j)) (fun _ j=>Ne.symm (fb k j)) i j
  have dis (i j : Fin 2) (ne : i≠j) (l k : Fin 2) : D i l≠D j k := by
    revert ne
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact fun ne=>False.elim (ne rfl)
    · exact fun _=>Ne.symm (ba k l)
    · exact fun _=>ba l k
    · exact fun ne=>False.elim (ne (congrArg Fin.succ (Subsingleton.elim i j)))
  obtain ⟨r,hr,rf⟩ := disjoint_dependent_group_retraction a (by omega) D F dis df fi
  let P : Nat→Fin (2+f)→Fin d→R := fun t=>Fin.addCases
    (fun i=>coordinates (fun j=>Z t (D i j)) (w t i)) (fun i=>Z t (F i))
  have eq t i : P t i=U t (twoPairGroupIndex i) := by
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · refine Fin.cases ?_ (fun j=>?_) j <;> simp [P,twoPairGroupIndex,U,D,w] <;> rfl
    · simp [P,twoPairGroupIndex,U]
  have ex i j (ne : i≠j) : ∃ l,0≤l ∧ RealConverges (fun t=>dot (P t i) (P t j)) l := by
    obtain ⟨l,h,L⟩ := limits _ _ (fun e=>ne (two_pair_group_index_injective i j e))
    refine ⟨l,h,?_⟩
    simpa only [eq] using L
  obtain ⟨l,l0,lL⟩ := nonnegative_score_limit_selection (fun t i j=>dot (P t i) (P t j)) ex
  exact nonnegative_cross_group_energy_lower a C full reg ho X hX T D F r dg fg hr rf w
    (fun t i j=>Fin.cases (α0 t) (fun _=>β0 t) i j)
    (fun t i=>Fin.cases (α1 t) (fun _=>β1 t) i) φ φ0 φ1 l l0 lL

set_option maxHeartbeats 3500000 in
theorem pair_singleton_retuned_energy {m d f : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (S : CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i,A i∈centroidBlocks C) (bg : ∀ i,B i∈centroidBlocks C) (sg : S∈centroidBlocks C)
    (fg : ∀ i,F i∈centroidBlocks C)
    (ba : ∀ i j,B i≠A j) (bs : ∀ i,B i≠S)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fs : ∀ i,F i≠S) (fi : ∀ i j,F i=F j→i=j)
    (θ β : Nat→Fin 2→R) (μ : Nat→R)
    (θ0 : ∀ t i,0≤θ t i) (β0 : ∀ t i,0≤β t i) (μ0 : ∀ t,0≤μ t)
    (θ1 : ∀ t,finSum (θ t)+μ t=1) (β1 : ∀ t,finSum (β t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let M := fun t j=>coordinates (fun i=>Z t (A i)) (θ t) j+μ t*Z t S j
    let Q := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    RealConverges (fun t=>dot (M t) (Q t)) 0 →
    (∀ i,RealConverges (fun t=>dot (M t) (Z t (F i))) 0) →
    (∀ i,RealConverges (fun t=>dot (Q t) (Z t (F i))) 0) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) 0) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((2+f:Nat):R)*((2+f:Nat):R)-((2+f:Nat):R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z M Q mq mf qf f0
  let a : Fin 2→Nat := Fin.cases 2 (fun _ : Fin 1=>1)
  let D : (i : Fin 2)→Fin (a i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (a i+1)→CentroidBlock m) (Fin.cases S A) (fun _=>B)
  let w : Nat→(i : Fin 2)→Fin (a i+1)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (a i+1)→R) (Fin.cases (μ t) (θ t)) (fun _=>β t)
  have dg i : ∀ j,D i j∈centroidBlocks C :=
    Fin.cases (fun j=>Fin.cases sg ag j) (fun _=>bg) i
  have df i : ∀ j k,D i j≠F k :=
    Fin.cases (fun j=>Fin.cases (fun k=>Ne.symm (fs k)) (fun j k=>Ne.symm (fa k j)) j)
      (fun _ j k=>Ne.symm (fb k j)) i
  have db (j : Fin 3) (k : Fin 2) : (Fin.cases S A : Fin 3→CentroidBlock m) j≠B k :=
    Fin.cases (Ne.symm (bs k)) (fun j=>Ne.symm (ba k j)) j
  have dis (i j : Fin 2) : i≠j→∀ l k,D i l≠D j k := by
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact fun ne=>False.elim (ne rfl)
    · exact fun _ l k=>db l k
    · exact fun _ l k=>Ne.symm (db k l)
    · exact fun ne=>False.elim (ne (congrArg Fin.succ (Subsingleton.elim i j)))
  obtain ⟨r,hr,rf⟩ := disjoint_dependent_group_retraction a (by omega) D F dis df fi
  have wa t : ∀ i j,0≤w t i j := Fin.cases (fun j=>Fin.cases (μ0 t) (θ0 t) j) (fun _=>β0 t)
  have sumA t : finSum (Fin.cases (μ t) (θ t))=1 := by
    rw [AwgnFieldProjection.finSum_succ]
    have H:=θ1 t
    change μ t+finSum (θ t)=1
    grind only
  have wm t : ∀ i,finSum (w t i)=1 := Fin.cases (sumA t) (fun _=>β1 t)
  have eM t : coordinates (fun j=>Z t (D 0 j)) (w t 0)=M t := by
    funext j
    unfold coordinates M
    rw [AwgnFieldProjection.finSum_succ]
    change μ t*Z t S j+finSum (fun i=>θ t i*Z t (A i) j)=_
    change μ t*Z t S j+finSum (fun i=>θ t i*Z t (A i) j)=finSum (fun i=>θ t i*Z t (A i) j)+μ t*Z t S j
    grind only
  let P : Nat→Fin (2+f)→Fin d→R := fun t=>Fin.addCases
    (fun i=>coordinates (fun j=>Z t (D i j)) (w t i)) (fun i=>Z t (F i))
  have gg t : ∀ (i : Fin 2),P t (Fin.castAdd f i)=Fin.cases (M t) (fun _ : Fin 1=>Q t) i := by
    intro i
    refine Fin.cases ?_ (fun i=>?_) i
    · simp only [P,Fin.addCases_left,Fin.cases_zero,eM]
    · simp only [P,Fin.addCases_left,Fin.cases_succ];rfl
  have ff t i : P t (Fin.natAdd 2 i)=Z t (F i) := by simp only [P,Fin.addCases_right]
  have lim (i j : Fin (2+f)) : i≠j→RealConverges (fun t=>dot (P t i) (P t j)) 0 := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;> refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · exact fun n=>False.elim (n rfl)
      · intro _;simpa only [gg,Fin.cases_zero,Fin.cases_succ] using mq
      · intro _;simpa only [gg,Fin.cases_zero,Fin.cases_succ,dot_comm (Q _) (M _)] using mq
      · exact fun n=>False.elim (n (congrArg (fun h : Fin 1=>Fin.castAdd f h.succ) (Subsingleton.elim i j)))
    · refine Fin.cases ?_ (fun i=>?_) i
      · intro _;simpa only [gg,ff,Fin.cases_zero] using mf j
      · intro _;simpa only [gg,ff,Fin.cases_succ] using qf j
    · refine Fin.cases ?_ (fun j=>?_) j
      · intro _;simpa only [gg,ff,Fin.cases_zero,dot_comm (Z _ (F i)) (M _)] using mf i
      · intro _;simpa only [gg,ff,Fin.cases_succ,dot_comm (Z _ (F i)) (Q _)] using qf i
    · intro _
      have H := limit_dot (fun t=>Z t (F i)) (fun t=>Z t (F j)) (fun _=>0) (fun _=>0) (f0 i) (f0 j)
      simpa only [ff,AwgnFieldProjection.dot_zero_right] using H
  exact nonnegative_cross_group_energy_lower a C full reg ho X hX T D F r dg fg hr rf w wa wm φ φ0 φ1
    (fun _ _=>0) (fun _ _ _=>AwgnFieldToolkit.le_refl) lim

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

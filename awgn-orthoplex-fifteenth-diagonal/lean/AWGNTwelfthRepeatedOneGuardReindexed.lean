import AWGNTwelfthSomeGuardsRepeatedHistory

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors)
open AwgnBisection (StrictSteps)

theorem singleton_join_then_singleton {n : Nat} {X : Type} (A : Fin n→X) (x y : X) :
    Fin.addCases (motive:=fun _=>X) (Fin.addCases (motive:=fun _=>X) A (fun _ : Fin 1=>x)) (fun _ : Fin 1=>y)=
      Fin.addCases (motive:=fun _=>X) A (Fin.cases (motive:=fun _=>X) x (fun _ : Fin 1=>y)) := by
  funext i
  refine Fin.addCases (m:=n) (n:=2) (motive:=fun i=>
    Fin.addCases (motive:=fun _=>X) (Fin.addCases (motive:=fun _=>X) A (fun _ : Fin 1=>x)) (fun _ : Fin 1=>y) i=
      Fin.addCases (motive:=fun _=>X) A (Fin.cases (motive:=fun _=>X) x (fun _ : Fin 1=>y)) i) ?_ ?_ i
  · intro j
    rw [show Fin.castAdd 2 j=Fin.castAdd 1 (Fin.castAdd 1 j) from Fin.ext rfl]
    rw [Fin.addCases_left,Fin.addCases_left,show Fin.castAdd 1 (Fin.castAdd 1 j)=Fin.castAdd 2 j from Fin.ext rfl,Fin.addCases_left]
  · intro j
    refine Fin.cases (motive:=fun j=>
      Fin.addCases (motive:=fun _=>X) (Fin.addCases (motive:=fun _=>X) A (fun _ : Fin 1=>x)) (fun _ : Fin 1=>y) (Fin.natAdd n j)=
      Fin.addCases (motive:=fun _=>X) A (Fin.cases (motive:=fun _=>X) x (fun _ : Fin 1=>y)) (Fin.natAdd n j)) ?_ ?_ j
    · rw [show Fin.natAdd n (0:Fin 2)=Fin.castAdd 1 (Fin.natAdd n (0:Fin 1)) from Fin.ext rfl,Fin.addCases_left,Fin.addCases_right]
      rw [show Fin.castAdd 1 (Fin.natAdd n (0:Fin 1))=Fin.natAdd n (0:Fin 2) from Fin.ext rfl,Fin.addCases_right]
      rfl
    · intro j
      rw [show Fin.natAdd n j.succ=Fin.natAdd (n+1) j from Fin.ext (by simp),Fin.addCases_right]
      rw [show Fin.natAdd (n+1) j=Fin.natAdd n j.succ from Fin.ext (by simp),Fin.addCases_right]
      rfl

set_option maxHeartbeats 11000000 in
theorem LowSomeGuardsInitialActivationSixResidual.head_absorbs_one_as_two {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+6)→R}
    (H : LowSomeGuardsInitialActivationSixResidual B i j d P y) (l : Fin B.b)
    (dl : d 0≠l) (cross : dot (v (B.D (d 0))) (v (B.D l))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (oz : O.weight=0) (c : R) (cp : 0<c) (anti : ∀ u,O.val u+c*v (B.D l) u=0)
    (eY : ∀ f,dot (v (B.D l)) (y f)=0) (eJ : dot (v (B.D l)) (P.cov j).pk.val=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) :
    Nonempty (LowSomeGuardsInitialActivationSixResidual B i j (Fin.cases (d 0) (fun _ : Fin 1=>l)) P y) := by
  let l' : Fin 1→Fin B.b := fun _=>l
  let Q : Fin 2→Fin B.b := Fin.cases (d 0) l'
  have d0 k : d k=d 0 := congrArg d (Subsingleton.elim k 0)
  have r : O.val=(fun j=> -(coordinates (fun k=>v (B.D (l' k))) (fun _=>c) j)) := by
    funext j
    have eq := anti j
    simp only [coordinates,l',AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    grind only
  obtain ⟨stage,mem,inj,fd,jd,ind,W,Y,J,E,ds,po⟩ := H.head_absorbs_some_spares_preserving_history l'
    (fun _ _ _=>Subsingleton.elim _ _) (fun k _=>by simpa only [l',d0] using dl)
    (fun k _=>by simpa only [l',d0] using cross) σ ss O oz _ (fun _=>cp) r (fun _=>eY) (fun _=>eJ) K0 sp
  have eqM : Fin.addCases (motive:=fun _=>CentroidBlock m) (B.activatesSomeSites i d) (fun k=>B.D (l' k))=B.activatesSomeSites i Q := by
    unfold TenthLowFamilyLabelsSixResidual.activatesSomeSites
    have e : (fun k=>B.D (d k))=(fun _ : Fin 1=>B.D (d 0)) := funext (fun k=>congrArg B.D (d0 k))
    rw [e]
    change Fin.addCases (motive:=fun _=>CentroidBlock m) (Fin.addCases (motive:=fun _=>CentroidBlock m) (B.A i) (fun _ : Fin 1=>B.D (d 0))) (fun _ : Fin 1=>B.D l)=_
    rw [singleton_join_then_singleton]
    congr 1
    funext k
    refine Fin.cases (motive:=fun k=>Fin.cases (B.D (d 0)) (fun _ : Fin 1=>B.D l) k=B.D (Q k)) rfl (fun _=>rfl) k
  have eqT : joinVectors (B.activatesSomeProbes i d) (fun k=>v (B.D (l' k)))=B.activatesSomeProbes i Q := by
    unfold TenthLowFamilyLabelsSixResidual.activatesSomeProbes joinVectors
    have e : (fun k=>v (B.D (d k)))=(fun _ : Fin 1=>v (B.D (d 0))) :=
      funext (fun k=>congrArg (fun l=>v (B.D l)) (d0 k))
    rw [e]
    change Fin.addCases (motive:=fun _=>Fin (n+6)→R)
      (Fin.addCases (motive:=fun _=>Fin (n+6)→R) (fun (k : Fin (B.k i))=>v (B.A i k.succ)) (fun _ : Fin 1=>v (B.D (d 0)))) (fun _ : Fin 1=>v (B.D l))=_
    rw [singleton_join_then_singleton]
    congr 1
    funext k
    exact Fin.cases (motive:=fun k=>Fin.cases (v (B.D (d 0))) (fun _ : Fin 1=>v (B.D l)) k=v (B.D (Q k))) rfl (fun _=>rfl) k
  rw [eqM,eqT] at stage
  refine ⟨⟨stage,eqM ▸ inj,eqM ▸ mem,eqM ▸ fd,eqM ▸ jd,eqT ▸ ind,eqT ▸ W,eqT ▸ Y,eqT ▸ J,eqT ▸ E,?_,?_⟩⟩
  · intro k no a
    have dk u : d u≠k := by rw [d0];exact no 0
    have lk u : l' u≠k := no (0:Fin 1).succ
    have h := ds k dk lk a
    rwa [←eqM]
  · intro k no a cross'
    have dk u : d u≠k := by rw [d0];exact no 0
    have od u : dot (v (B.D (d u))) (v (B.D k))=0 := by rw [d0];exact cross' 0
    have ol u : dot (v (B.D (l' u))) (v (B.D k))=0 := cross' (0:Fin 1).succ
    have h := po k dk od ol a
    rwa [←eqT]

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

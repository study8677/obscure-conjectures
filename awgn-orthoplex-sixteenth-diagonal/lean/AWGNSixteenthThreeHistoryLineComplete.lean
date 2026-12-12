import AWGNSixteenthThreeHistoryLineOneAnchor

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

variable {m n f h : Nat} {base : List (CentroidBlock m)}
  {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+8)→R}
  {B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=8) base ω v h}
  {Z : Nat→CentroidBlock m→Fin (n+8)→R} {s : Nat→R} {K : R}
  {P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=8) (fun D=>D∈base) Z s K B.A ω v B.l}
  {y : Fin f→Fin (n+8)→R} {q d : Nat} {C : Fin q→Fin B.q} {D₀ : Fin d→Fin B.b}


set_option maxHeartbeats 27000000 in
theorem D16ThreeHistoryResidualLinePacket.exact_with_one_spare_eight
    (J : D16ThreeHistoryResidualLinePacket P y C D₀)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a))
    (one : q+d=1) :
    ∃ a,Nonempty (DependentSizedSubtargetWitness a (fun D=>D∈base) Z B.F (3+f)) := by
  let x (i : Fin 3) := d16ThreeHistoryLabel q (d+f) i
  let c (i : Fin q) : Fin ((((q+1)+1)+1)+(d+f)) := Fin.castAdd (d+f) i.succ.succ.succ
  let r (i : Fin d) : Fin ((((q+1)+1)+1)+(d+f)) := Fin.natAdd (((q+1)+1)+1) (Fin.castAdd f i)
  let t (i : Fin f) : Fin ((((q+1)+1)+1)+(d+f)) := Fin.natAdd (((q+1)+1)+1) (Fin.natAdd d i)
  let V : Fin ((((q+1)+1)+1)+(d+f))→Fin (n+8)→R :=
    Fin.addCases (Fin.cases (J.X 0).val (Fin.cases (J.X 1).val (Fin.cases (J.X 2).val
      (fun i=>(P.cov (C i)).pk.val)))) (Fin.addCases (fun i=>v (B.D (D₀ i))) y)
  let g : Fin ((((q+1)+1)+1)+(d+f))→R :=
    Fin.addCases (Fin.cases (J.X 0).weight (Fin.cases (J.X 1).weight (Fin.cases (J.X 2).weight
      (fun i=>(P.cov (C i)).pk.weight)))) (Fin.addCases (fun _ : Fin d=>(0:R)) (fun _ : Fin f=>1))
  let pair : ExactPlanePairCircuit V g := J.pair
  have vx i : V (x i)=(J.X i).val := by
    rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl <;>
      first | exact Fin.addCases_left _ | rfl
  have gx i : g (x i)=(J.X i).weight := by
    rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl <;>
      first | exact Fin.addCases_left _ | rfl

  obtain ⟨a,i,hi⟩ := J.has_history_on_pair one
  let b := Fin.rev a
  have ab : b≠a := (by decide : ∀ a : Fin 2,Fin.rev a≠a) a
  have ne : pair.I b≠x i := fun e=>ab (pair.inj (e.trans hi.symm))
  rcases J.role b with ⟨j,hj⟩|⟨u,hu⟩|⟨u,hu⟩
  · have ij : i≠j := fun e=>ne (hj.trans (congrArg x e.symm))
    obtain ⟨a,w⟩ := J.exact_if_two_histories_eight sp yl i j ij ⟨a,hi⟩ ⟨b,hj⟩
    have e : (q+d+2)+f=3+f := by omega
    exact ⟨a,e ▸ w⟩
  · have hij : x i≠c u := fun e=>ne (hu.trans e.symm)
    obtain ⟨β,bp,iz,pz,opp,ort⟩ := pair.specified_pair_normalizes_eight (x i) (c u) hij ⟨a,hi⟩ ⟨b,hu⟩
    obtain ⟨j,k,ij,ik,jk⟩ := (by decide : ∀ i : Fin 3,∃ j k,i≠j ∧ i≠k ∧ j≠k) i
    let p := (P.cov (C u)).pk.val
    have pv : V (c u)=p := by simp only [V,c,p,Fin.addCases_left,Fin.cases_succ]
    have outside (a : Fin 3) : x a≠c u := by
      intro e
      have h:=congrArg Fin.val e
      change a.val=u.val+1+1+1 at h
      have ht:=a.isLt
      omega
    have fy a : dot p (y a)=0 := by
      have ofi : t a≠x i := by
        intro e
        have h:=congrArg Fin.val e
        change q+1+1+1+(d+a.val)=i.val at h
        have ht:=i.isLt
        omega
      have ofu : t a≠c u := by
        intro e
        have h:=congrArg Fin.val e
        change q+1+1+1+(d+a.val)=u.val+1+1+1 at h
        have ht:=u.isLt
        omega
      simpa only [V,pv,t,Fin.addCases_right] using ort _ ofi ofu
    have ho a (h : i≠a) : dot p (J.X a).val=0 := by
      simpa only [vx,pv] using ort (x a) (fun e=>h (d16ThreeHistoryLabel_inj q (d+f) e.symm)) (outside a)
    exact ⟨3,J.finish_one_history_cover_eight K0 sp yl i j k ij ik jk u β bp
      (by simpa only [gx] using iz) (by simpa only [g,c,Fin.addCases_left,Fin.cases_succ] using pz)
      (by simpa only [vx,pv] using opp) fy (ho j ij) (ho k ik)⟩
  · have hij : x i≠r u := fun e=>ne (hu.trans e.symm)
    obtain ⟨β,bp,iz,_,opp,ort⟩ := pair.specified_pair_normalizes_eight (x i) (r u) hij ⟨a,hi⟩ ⟨b,hu⟩
    obtain ⟨j,k,ij,ik,jk⟩ := (by decide : ∀ i : Fin 3,∃ j k,i≠j ∧ i≠k ∧ j≠k) i
    let p := v (B.D (D₀ u))
    have pv : V (r u)=p := by simp only [V,r,p,Fin.addCases_left,Fin.addCases_right]
    have outside (a : Fin 3) : x a≠r u := by
      intro e
      have h:=congrArg Fin.val e
      change a.val=q+1+1+1+u.val at h
      have ht:=a.isLt
      omega
    have fy a : dot p (y a)=0 := by
      have ofi : t a≠x i := by
        intro e
        have h:=congrArg Fin.val e
        change q+1+1+1+(d+a.val)=i.val at h
        have ht:=i.isLt
        omega
      have ofu : t a≠r u := by
        intro e
        have h:=congrArg Fin.val e
        change q+1+1+1+(d+a.val)=q+1+1+1+u.val at h
        have ht:=u.isLt
        omega
      simpa only [V,pv,t,Fin.addCases_right] using ort _ ofi ofu
    have ho a (h : i≠a) : dot p (J.X a).val=0 := by
      simpa only [vx,pv] using ort (x a) (fun e=>h (d16ThreeHistoryLabel_inj q (d+f) e.symm)) (outside a)
    exact ⟨3,J.finish_one_history_raw_eight K0 sp yl i j k ij ik jk u β bp
      (by simpa only [gx] using iz) 
      (by simpa only [vx,pv] using opp) fy (ho j ij) (ho k ik)⟩
end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"

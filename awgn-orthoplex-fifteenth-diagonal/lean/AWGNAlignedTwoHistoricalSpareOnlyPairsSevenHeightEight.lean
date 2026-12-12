import AWGNAlignedHistoricalGuardFullTerminalSevenHeightEight
import AWGNAlignedTwoHistoricalSpareCodimTwoSeven
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven
import AWGNPreparedFamilyRelativeScores
import AWGNThreeRayPlaneCircuit
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem aligned_two_historical_spare_only_pairs_seven_height_eight {m n a b e h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {T : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B T)
    (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ai : Function.Injective A) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0)
    (da : ∀ i,D≠A i) (db : ∀ i,D≠B i)
    (DV : ∃ j,v D j≠0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+h=5)
    (DI : CoordinateIndependent (joinVectors E T))
    (DW : ∀ i j,dot (W0 i) (joinVectors E T j)=0)
    (DA : ∀ i,dot (joinVectors E T i) PA.val=0)
    (DB : ∀ i,dot (joinVectors E T i) PB.val=0)
    (DD : ∀ i,dot (joinVectors E T i) (v D)=0)
    (DY : ∀ i j,dot (joinVectors E T i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    let R' := R0.withExactScheduleSix L.σ time
    let τ := fun t=>L.σ (σ t)
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))
    let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (R'.θ (σ t))
    let RA := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (U t)
    let RB := fun t=>orthogonalResidual (fun j=>W (τ t) (PB.block.p j)) (PB.block.hp t) (V t)
    let X : Fin 3→Fin (n+7)→R := Fin.cases PA.val (Fin.cases PB.val (fun _ : Fin 1=>v D))
    let Ω : Fin 3→R := Fin.cases PA.weight (Fin.cases PB.weight (fun _ : Fin 1=>0))
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z F (f+1) ∨
    (RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (RA t) (RB t)) K ∧
      (∃ i j : Fin 3,i≠j ∧ Ω i=0 ∧ Ω j=0 ∧ PositivePairCancellation (X i) (X j) ∧
        (∀ k,k≠i→k≠j→dot (X i) (X k)=0 ∧ dot (X j) (X k)=0) ∧
        (∀ k,dot (X i) (y k)=0 ∧ dot (X j) (y k)=0))) := by
  intro R' τ U V RA RB X Ω
  classical
  rcases aligned_two_historical_spare_codim_two_seven L R0 time σ ss PA PB ag bg ba D dg dz da db DV F fg fi fa fb df y yl dim
      DI DW DA DB DD DY WL sp iw iv with done|⟨rel,supp⟩
  · exact Or.inl done
  rcases supp with pair|⟨az,bz,yz,⟨a',b',c',ap,bp,cp,Heq⟩,ind⟩
  · exact Or.inr (Or.inr ⟨rel,pair⟩)
  let E' := joinVectors E T
  have vi : CoordinateIndependent (Fin.cases PB.val (fun _ : Fin 1=>v D)) := ind
  let H0 : Fin (2+(e+h))→Fin (n+7)→R := joinVectors (Fin.cases PB.val (fun _ : Fin 1=>v D)) E'
  have hI : CoordinateIndependent H0 := AwgnFieldProjection.independent_orthogonal_join _ _ vi DI
    (fun i j=>Fin.cases (motive:=fun i=>dot (Fin.cases PB.val (fun _ : Fin 1=>v D) i) (E' j)=0)
      ((dot_comm _ _).trans (DB j)) (fun _=>(dot_comm _ _).trans (DD j)) i)
  let target : Fin (((e+h)+1)+1)→Fin (n+7)→R := joinVectors (Fin.cases PB.val E') (fun _ : Fin 1=>v D)
  let conv (i : Fin (((e+h)+1)+1)) : Fin (2+(e+h)) :=
    Fin.addCases (motive:=fun _=>Fin (2+(e+h)))
      (Fin.cases (Fin.castAdd (e+h) (0:Fin 2)) (Fin.natAdd 2)) (fun _ : Fin 1=>Fin.castAdd (e+h) (1:Fin 2)) i
  have ca i : conv ((Fin.castAdd 1 i))=
      Fin.cases (Fin.castAdd (e+h) (0:Fin 2)) (Fin.natAdd 2) i := Fin.addCases_left i
  have cb i : conv (Fin.natAdd ((e+h)+1) i)=Fin.castAdd (e+h) (1:Fin 2) := Fin.addCases_right i
  have av i : (conv (Fin.castAdd 1 i)).val=if i.val=0 then 0 else i.val+1 := by
    refine Fin.cases (motive:=fun i=>(conv (Fin.castAdd 1 i)).val=if i.val=0 then 0 else i.val+1) ?_ ?_ i
    · rw [ca];rfl
    · intro i
      rw [ca,Fin.cases_succ]
      simp [Fin.val_natAdd]
      omega
  have cI : Function.Injective conv := by
    intro i j f
    have h := congrArg Fin.val f
    revert h
    refine Fin.addCases (motive:=fun i=>(conv i).val=(conv j).val→i=j) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>(conv (Fin.castAdd 1 i)).val=(conv j).val→Fin.castAdd 1 i=j) ?_ ?_ j
      · intro j h
        rw [av,av] at h
        apply congrArg (Fin.castAdd 1)
        apply Fin.ext
        split at h <;> split at h <;> omega
      · intro j h
        rw [av,cb] at h
        change (if i.val=0 then 0 else i.val+1)=1 at h
        split at h <;> omega
    · intro i
      refine Fin.addCases (motive:=fun j=>(conv (Fin.natAdd ((e+h)+1) i)).val=(conv j).val→Fin.natAdd ((e+h)+1) i=j) ?_ ?_ j
      · intro j h
        rw [cb,av] at h
        change 1=(if j.val=0 then 0 else j.val+1) at h
        split at h <;> omega
      · intro j _
        exact congrArg (Fin.natAdd ((e+h)+1)) (Subsingleton.elim i j)
  have rr : (fun i=>H0 (conv i))=target := by
    funext i
    refine Fin.addCases (motive:=fun i=>H0 (conv i)=target i) ?_ ?_ i
    · intro i
      refine Fin.cases (motive:=fun i=>H0 (conv (Fin.castAdd 1 i))=target (Fin.castAdd 1 i)) ?_ ?_ i
      · rw [ca,Fin.cases_zero];simp only [H0,target,joinVectors,Fin.addCases_left,Fin.cases_zero]
      · intro i
        rw [ca,Fin.cases_succ];simp only [H0,target,joinVectors,Fin.addCases_left,Fin.addCases_right,Fin.cases_succ]
    · intro i
      rw [cb];simp only [H0,target,joinVectors,Fin.addCases_left,Fin.addCases_right]
      rfl
  have TI : CoordinateIndependent target :=
    rr ▸ independent_injective_owner_subframe H0 hI conv (fun _ _ z=>cI z)
  have TW w i : dot (W0 w) (target i)=0 :=
    Fin.addCases (motive:=fun i=>dot (W0 w) (target i)=0)
      (fun i=>by
        simp only [target,joinVectors,Fin.addCases_left]
        exact Fin.cases (motive:=fun i=>dot (W0 w) (Fin.cases PB.val E' i)=0)
          (PB.orthW w) (fun j=>DW w j) i)
      (fun _=>by
        simp only [target,joinVectors,Fin.addCases_right]
        have geo := physical_mixed_frame_limit_geometry W W0 WL Z o (fun D=>D∈base) s K H Q S G fr
        exact geo.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
          (fun _=>compact_weight_profile_mass _ _) (iv _ dg) w) i
  have nz (u : R) (x : Fin (n+7)→R) (z : u=0) (m : u+coordSize x=1) : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    rw [z,E] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  let r := b'/a'
  let c := c'/a'
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
  have cp' : 0<c := (dual_positive_quantities_nonzero _ _ cp ap).2.2.2
  have opp : PA.val=(fun j=> -(r*PB.val j+c*v D j)) := by
    funext j
    have m := awgn_normalize_quad a' b' c' 0 (PA.val j) (PB.val j) (v D j) 0 ap (by
      simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using Heq j)
    dsimp [r,c]
    grind only
  have ty u i : dot (target u) (y i)=0 := by
    refine Fin.addCases (motive:=fun u=>dot (target u) (y i)=0) ?_ ?_ u
    · intro k
      simp only [target,joinVectors,Fin.addCases_left]
      exact Fin.cases (motive:=fun k=>dot (Fin.cases PB.val E' k) (y i)=0) (yz 1 i) (fun j=>DY j i) k
    · intro _
      simpa only [target,joinVectors,Fin.addCases_right,show (2:Fin 3)=(1:Fin 2).succ from rfl,
        show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using yz 2 i
  exact Or.inr (Or.inl (aligned_historical_heads_guard_full_terminal_seven_height_eight L R0 time σ ss PA PB ag bg ai bi (fun i j=>Ne.symm (ba j i))
    D dg dz da db sp WL iw iv r c rp cp' az bz opp (nz _ _ az PA.mass) (nz _ _ bz PB.mass) TI TW (by omega)
    F fg fa fb (fun i=>Ne.symm (df i)) y yl ty rel))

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

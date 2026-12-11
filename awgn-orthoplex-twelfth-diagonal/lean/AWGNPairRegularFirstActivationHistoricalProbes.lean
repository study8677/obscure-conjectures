import AWGNPairRegularHistoricalPhysicalPacket
import AWGNPairRegularPriorProbeRows
import AWGNPairRegularFullSupportPhysicalOwned
import AWGNManyAtomPartialPhysicalCancel
import AWGNFullSupportOwnRateFromGauges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 19000000 in
theorem physical_pair_regular_first_activation_historical_probes {m n b d : Nat}
    (W : Nat→Fin n→Fin d→R) (_W0 : Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (inj : Function.Injective (pairRegularSites A B))
    (s w LA : Nat→R) (α : Nat→Fin 2→R) (z : Nat→Fin b→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i)
    (am : ∀ t,finSum (α t)=1)
    (a x : Fin d→R) (v : Fin b→Fin d→R) (c : Fin b→R)
    (cp : ∀ i,0<c i) (ant : x=(fun j=> -(coordinates v c j)))
    (EI : CoordinateIndependent (Fin.cases (fun j=>a j/dot a a) v))
    (LA0 : ∀ t,0≤LA t)
    (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (rz : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (vL : ∀ i j,RealConverges (fun t=>z t i*Z t (B i) j) (v i j))
    (canon : ∀ t i,z t i*centroidRawProfile (Z t (B i))=1) :
    let hw := fr.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α w a x →
    ∀ (Owned : Nat→Fin d→R),
    (∀ j,RealConverges (fun t=>w t*Owned t j) (x j)) →
    (∀ i,RelativeScoreTail (fun t=>dot (U t) (Z t (B i)))
      (fun t=>dot (Owned t) (Z t (B i))) K) →
    (∀ i j,RealConverges (fun t=>z t i*orthogonalResidual (W t) (hw t) (Z t (B i)) j) (v i j)) →
    ∃ J : Nat,∃ θ : Nat→Fin (2+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (pairRegularSites A B l)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (Fin.cases (fun j=>a j/dot a a) v i)
        (orthogonalResidual (W (t+J)) (hw (t+J)) (coordinates (fun j=>Z (t+J) (pairRegularSites A B j)) (θ t)))=0) ∧
      ∃ g : Nat→R, (∀ t,0<g t) ∧
        (∀ j,RealConverges (fun t=>g t*orthogonalResidual (W (t+J)) (hw (t+J))
          (coordinates (fun i=>Z (t+J) (pairRegularSites A B i)) (θ t)) j) 0) ∧
        (∀ i,RealConverges (fun t=>s (t+J)/(g t*θ t i)) 0) ∧
        (∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (t+J)) (fun t=>θ t i) (fun t=>θ t j)
          (fun t=>centroidRawProfile (Z (t+J) (pairRegularSites A B i))) (fun t=>centroidRawProfile (Z (t+J) (pairRegularSites A B j)))) ∨
          (NestedDirectedSharpGauges (fun t=>s (t+J)) (fun t=>θ t i) (fun t=>θ t j)
            (fun t=>K-dot (Z (t+J) (pairRegularSites A B i)) (Z (t+J) (pairRegularSites A B j))))) ∧
        ∃ D : Nat→Fin (b+1)→Fin (2+b)→R,
          (∀ i j,RealConverges (fun t=>coordinates
            (fun k=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (pairRegularSites A B k))) (D t i) j)
            (Fin.cases (fun j=>a j/dot a a) v i j)) ∧
          (∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t i j/(g t*θ t j))≤C) := by
  intro hw U PA Owned ownedL rel projB
  obtain ⟨αp,xL,_,sa,δ,δp,δL,room⟩ := PA
  let Y := fun t i=>orthogonalResidual (W t) (hw t) (Z t (A i))
  let T := fun t i=>orthogonalResidual (W t) (hw t) (Z t (B i))
  have AB j := nested_fine_macro_deficit_limit U (fun t=>Z t (B j)) Owned (fun t=>Z t (B j))
    w (fun t=>z t j) K x (v j) (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (zp t j))
    wL (zL j) ownedL (vL j) (rel j)
  let E := fun (_ : Fin 1) j=>a j/dot a a
  have size : 1+b=b+1 := by omega
  let Ref : Fin (b+1)→Fin d→R := Fin.cases (fun j=>a j/dot a a) v
  have Eeq i : joinVectors E v i=Ref (Fin.cast size i) := by
    refine Fin.addCases (motive:=fun i=>joinVectors E v i=Ref (Fin.cast size i)) ?_ ?_ i
    · intro j
      have h : Fin.cast size (Fin.castAdd b j)=0 := Fin.ext (by have e : j=0 := Subsingleton.elim _ _;subst j;rfl)
      rw [h]
      exact Fin.addCases_left _
    · intro j
      have H : Fin.cast size (Fin.natAdd 1 j)=j.succ := Fin.ext (by change 1+j.val=j.val+1;omega)
      rw [H]
      exact Fin.addCases_right _
  have EInd : CoordinateIndependent (joinVectors E v) := by
    rw [funext Eeq]
    exact independent_rows_cast size _ EI
  let δv : Nat→Fin 1→Fin 2→R := fun t _=>Fin.cases (δ t) (fun _ : Fin 1=> -(δ t))
  have EL i j : RealConverges (fun t=>coordinates (Y t) (δv t i) j) (E i j) := by
    have e t : coordinates (Y t) (δv t i) j=δ t*(Y t 0 j-Y t 1 j) := by
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change δ t*Y t 0 j+(-(δ t)*Y t 1 j+0)=_
      grind only
    simpa only [e,E] using δL j
  have room' (_ : Fin 1) i : ∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→
      realAbs (δv t 0 i/(w t*α t i))≤B := by
    obtain ⟨N,H⟩ := room i
    refine ⟨2,by grind only,N,fun t ht=>?_⟩
    have C := H t ht
    revert C
    refine Fin.cases ?_ (fun j=>?_) i <;> intro C
    · unfold δv
      rw [Fin.cases_zero,realAbs,ite_eq_left C.1]
      exact C.2
    · have E : -(δ t)/(w t*α t j.succ)= -(δ t/(w t*α t j.succ)) := by grind only
      change realAbs (-(δ t)/(w t*α t j.succ))≤2
      rw [E]
      apply multiscale_abs_of_box
      constructor <;> grind only
  obtain ⟨J,α',β,box,βp,βL,zero,small⟩ := moving_many_atom_partial_physical_cancel E v EInd
    Y T α δv w z wp αp zp EL projB x c cp ant xL
    (fun i j=>by have H : i=0 := Subsingleton.elim _ _;rw [H];exact room' 0 j)
  let Sh := fun (f : Nat→R) (c : R) (P : RealConverges f c)=>convergence_after_common_tail f c P J
  have sw : RealConverges (fun t=>s t/w t) 0 := by
    apply nested_room_from_pointwise_comparison s (fun t=>w t*α t 0) w 1
      (fun t=>le_of_lt (sp t)) (fun t=>mul_pos (wp t) (αp t 0)) wp (by grind only) ?_ (sa 0)
    intro t
    have U := nonnegative_finSum_term_le (α t) (fun i=>le_of_lt (αp t i)) 0
    rw [am t] at U
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left U (le_of_lt (wp t))
    grind only
  let θ := fun t i=>pairRegularSites (α' t) (β t) i/finSum (pairRegularSites (α' t) (β t))

  have zj t : (fun i=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (pairRegularSites A B i)))=
      pairRegularSites (Y (t+J)) (T (t+J)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>orthogonalResidual (W (t+J)) (hw (t+J))
      (Z (t+J) (pairRegularSites A B i))=pairRegularSites (Y (t+J)) (T (t+J)) i) ?_ ?_ i
    · intro i
      change orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (pairRegularSites A B (pairRegularA i)))=
        pairRegularSites (Y (t+J)) (T (t+J)) (pairRegularA i)
      simp only [Y,pairRegular_A]
    · intro i
      change orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (pairRegularSites A B (pairRegularB i)))=
        pairRegularSites (Y (t+J)) (T (t+J)) (pairRegularB i)
      simp only [T,pairRegular_B]
  let U := fun t=>pairRegularSites (α' t) (β t)
  let XX := fun t i=>Z (t+J) (pairRegularSites A B i)
  have norm t := pair_regular_mass_normalization (α (t+J)) (α' t) (β t) (am (t+J))
    (fun i=>(box t i).1) (βp t) (fun i=>(box t i).2.1) (fun i=>(box t i).2.2)
  have capAB t i j : dot (Z t (A i)) (Z t (B j))≤K := by
    have ne : A i≠B j := by
      intro h
      have h' : pairRegularSites A B (pairRegularA i)=pairRegularSites A B (pairRegularB j) := by
        simpa only [pairRegular_A,pairRegular_B] using h
      have h'' := congrArg (fun i : Fin (2+b)=>i.val) (inj h')
      change i.val=2+j.val at h''
      omega
    exact fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (ag i) (bg j) ne
  have gm i : good (pairRegularSites A B i) := by
    refine Fin.addCases (motive:=fun i=>good (pairRegularSites A B i)) ?_ ?_ i
    · intro j
      change good (pairRegularSites A B (pairRegularA j))
      simpa only [pairRegular_A] using ag j
    · intro j
      change good (pairRegularSites A B (pairRegularB j))
      simpa only [pairRegular_B] using bg j
  have eqX t : pairRegularSites (fun i=>Z (t+J) (A i)) (fun i=>Z (t+J) (B i))=XX t := by
    funext i
    refine Fin.addCases (motive:=fun i=>pairRegularSites (fun i=>Z (t+J) (A i)) (fun i=>Z (t+J) (B i)) i=XX t i) ?_ ?_ i
    · intro i
      change pairRegularSites _ _ (pairRegularA i)=XX t (pairRegularA i)
      simp only [XX,pairRegular_A]
    · intro i
      change pairRegularSites _ _ (pairRegularB i)=XX t (pairRegularB i)
      simp only [XX,pairRegular_B]
  have sh := pair_regular_full_support_sharp (fun t i=>Z (t+J) (A i)) (fun t i=>Z (t+J) (B i))
    (fun t=>α (t+J)) α' (fun t=>z (t+J)) β (fun t=>s (t+J)) (fun t=>w (t+J)) K c (fun i=> -(dot x (v i))) v
    (fun t=>αp _) (fun t i=>(box t i).1) βp (fun t=>wp _) (fun t=>zp _) cp (fun t=>am _)
    (fun t i=>(box t i).2.1) (fun t i=>(box t i).2.2) (fun t=>capAB _) (fun i=>Sh _ _ (AB i))
    (fun i=>Sh _ _ (zL i)) (fun i j=>Sh _ _ (vL i j)) (fun i=>Sh _ _ (sa i)) (fun i=>Sh _ _ (rz i)) βL
  obtain ⟨co,_⟩ := pair_regular_full_support_free_coarse (fun t=>s (t+J)) (fun t=>w (t+J)) (fun t=>LA (t+J))
    (fun t i=>centroidRawProfile (Z (t+J) (A i))) (fun t=>α (t+J)) α'
    (fun t i=>centroidRawProfile (Z (t+J) (B i))) (fun t=>z (t+J)) β c
    (fun t=>sp _) (fun t=>wp _) (fun t=>zp _) βp cp (fun t=>αp _) (fun t=>am _)
    (fun t i=>(box t i).2.1) (fun t i=>(box t i).2.2) (fun t=>LA0 _)
    (fun t i=>site_profile_ge_one (fun _ : Fin 1=>Z (t+J) (A i)) 0) (fun _ _=>centroid_raw_profile_nonneg _)
    (fun t=>major _) (Sh _ _ shr) (Sh _ _ sL) (Sh _ _ wL) (fun i=>Sh _ _ (zL i))
    (Sh _ _ sw) (fun i=>Sh _ _ (rz i)) βL (fun i=>Sh _ _ (fr.1 _ (bg i)))
  let cpred i j := NestedPairCoarseGauges (fun t=>s (t+J)) (fun t=>U t i) (fun t=>U t j)
      (fun t=>centroidRawProfile (XX t i)) (fun t=>centroidRawProfile (XX t j))
  have same i j (g : pairRegularGroup i=pairRegularGroup j) : cpred i j := by
    revert g
    refine Fin.addCases (motive:=fun i=>pairRegularGroup i=pairRegularGroup j→cpred i j) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>pairRegularGroup (pairRegularA i)=pairRegularGroup j→cpred (pairRegularA i) j) ?_ ?_ j
      · intro j _
        change cpred (pairRegularA i) (pairRegularA j)
        simpa only [cpred,U,XX,pairRegular_A] using co i j
      · intro j g
        change pairRegularGroup (pairRegularA i)=pairRegularGroup (pairRegularB j) at g
        have H : 0=(j.succ : Fin (b+1)) := by simpa only [pairRegularGroup,pairRegular_A,pairRegular_B] using g
        exact False.elim (Fin.succ_ne_zero _ H.symm)
    · intro i
      refine Fin.addCases (motive:=fun j=>pairRegularGroup (pairRegularB i)=pairRegularGroup j→cpred (pairRegularB i) j) ?_ ?_ j
      · intro j g
        change pairRegularGroup (pairRegularB i)=pairRegularGroup (pairRegularA j) at g
        have H : (i.succ : Fin (b+1))=0 := by simpa only [pairRegularGroup,pairRegular_A,pairRegular_B] using g
        exact False.elim (Fin.succ_ne_zero _ H)
      · intro j g
        change pairRegularGroup (pairRegularB i)=pairRegularGroup (pairRegularB j) at g
        change cpred (pairRegularB i) (pairRegularB j)
        have H : i.succ=j.succ := by simpa only [pairRegularGroup,pairRegular_A,pairRegular_B] using g
        have EQ : i=j := Fin.ext (by have G:=congrArg (fun z : Fin (b+1)=>z.val) H;change i.val+1=j.val+1 at G;omega)
        subst j
        let n := fun t=>centroidRawProfile (Z (t+J) (B i))
        have nL := Sh _ _ (fr.1 _ (bg i))
        have sq := limit_mul _ _ _ _ nL nL
        rw [AwgnFieldToolkit.zero_mul] at sq
        have eq : (fun t=>s (t+J)*n t*(s (t+J)*n t))=(fun t=>s (t+J)*s (t+J)*n t*n t) := by
          funext t;grind only
        rw [eq] at sq
        refine ⟨⟨fun t=>β t i,(fun _=>1),(fun _=>1),n,n,fun t=>βp t i,
          (fun _=>by grind only),(fun _=>by grind only),(fun _=>centroid_raw_profile_nonneg _),?_,?_,?_,?_,sq⟩⟩
        all_goals simp only [U,XX,pairRegular_B,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.mul_one,n]
        all_goals (first | exact fun _=>AwgnFieldToolkit.le_refl | intro t;have P:=βp t i;grind only)
  have rate := full_support_weighted_rates_from_nested_gauges XX U (fun t=>s (t+J)) (fun t=>finSum (U t))
    pairRegularGroup K K0 (fun t=>sp _) (fun t=>(norm t).2.2.1) (fun t=>(norm t).2.1)
    (fun t i j ne=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (gm _) (gm _) (fun e=>ne (inj e)))
    same (fun i j ne=>by simpa only [U,eqX] using sh i j ne)
  have θeq t : θ t=(fun i=>(1/finSum (U t))*U t i) := by funext i;dsimp [θ,U];grind only
  have projEq t : orthogonalResidual (W (t+J)) (hw (t+J))
      (coordinates (fun j=>Z (t+J) (pairRegularSites A B j)) (θ t))=
      (fun j=>(1/finSum (U t))*(coordinates (Y (t+J)) (α' t) j+coordinates (T (t+J)) (β t) j)) := by
    rw [weighted_projection_residual_commute,zj,θeq,AwgnFieldProjection.coordinates_scale,pair_regular_coordinates]
  have probe t i : dot (Fin.cases (fun j=>a j/dot a a) v i)
      (orthogonalResidual (W (t+J)) (hw (t+J)) (coordinates (fun j=>Z (t+J) (pairRegularSites A B j)) (θ t)))=0 := by
    rw [projEq,dot_scale_right_real]
    have T := Eeq (Fin.cast size.symm i)
    simp only [Fin.cast_cast,Fin.cast_refl,id,Ref] at T
    rw [←T,zero,AwgnFieldToolkit.mul_zero]
  refine ⟨J,θ,fun t=>(norm t).2.2.2.1,fun t=>(norm t).2.2.2.2.1,rate,probe,?_⟩
  let g := fun t=>w (t+J)*finSum (U t)
  have gp t : 0<g t := mul_pos (wp _) (norm t).2.1
  have gSmall j : RealConverges (fun t=>g t*orthogonalResidual (W (t+J)) (hw (t+J))
      (coordinates (fun i=>Z (t+J) (pairRegularSites A B i)) (θ t)) j) 0 := by
    have eq t : g t*orthogonalResidual (W (t+J)) (hw (t+J))
        (coordinates (fun i=>Z (t+J) (pairRegularSites A B i)) (θ t)) j=
        w (t+J)*(coordinates (Y (t+J)) (α' t) j+coordinates (T (t+J)) (β t) j) := by
      rw [projEq]
      have B := div_mul_cancel (a:=(1:R)) (show finSum (U t)≠0 by have H:=(norm t).2.1;grind only)
      dsimp [g]
      grind only
    simpa only [eq] using small j
  have Sid i : pairSupportIn (fun j : Fin b=>j) i=i := by
    refine Fin.addCases (motive:=fun i=>pairSupportIn (fun j : Fin b=>j) i=i) ?_ ?_ i
    · intro i;exact pair_support_in_left _ i
    · intro i;exact pair_support_in_right _ i
  have ⟨_,_,_,_,_,room0,aEq,bL,_,prev,_⟩ :=
    pair_regular_historical_physical_packet (fun t i=>Z (t+J) (A i)) (fun t i=>Z (t+J) (B i))
      (fun j : Fin b=>j) (fun {_ _} e=>e) (fun t=>s (t+J)) (fun t=>w (t+J)) (fun t=>LA (t+J))
      (fun t=>α (t+J)) α' β β (fun t=>z (t+J)) K c (fun i=> -(dot x (v i))) v
      (fun t=>sp _) (fun t=>wp _) (fun t=>zp _) (fun t=>αp _) (fun t i=>(box t i).1) (fun t=>am _)
      (fun t i=>le_of_lt (βp t i)) βp (fun _ _=>AwgnFieldToolkit.le_refl)
      (fun _ _=>rfl) (fun t i h=>False.elim (h i rfl))
      (fun t i=>(box t i).2.1) (fun t i=>(box t i).2.2) cp (fun t=>LA0 _) (fun t=>major _)
      (Sh _ _ shr) (fun t=>capAB _) (fun j=>Sh _ _ (AB j)) (Sh _ _ wL) (fun i=>Sh _ _ (zL i))
      (fun i j=>Sh _ _ (vL i j)) (fun i=>Sh _ _ (sa i)) (fun i=>Sh _ _ (rz i)) βL (fun t=>canon _)
  let Xp := fun t i=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (pairRegularSites A B i))
  have eqA t i : g t*θ t (pairRegularA i)=w (t+J)*α' t i := by
    simpa only [Sid] using aEq t i
  have eqB i : RealConverges (fun t=>g t*θ t (pairRegularB i)/z (t+J) i) (c i) := by
    simpa only [Sid] using bL i
  have DL j : RealConverges (fun t=>δ (t+J)*(Xp t (pairRegularA 0) j-Xp t (pairRegularA 1) j)) (a j/dot a a) :=
    by simpa only [Xp,pairRegular_A,Y] using Sh _ _ (δL j)
  have VL i j : RealConverges (fun t=>z (t+J) i*Xp t (pairRegularB i) j) (v i j) :=
    by simpa only [Xp,pairRegular_B] using Sh _ _ (projB i j)
  obtain ⟨D,dL,dR⟩ := pair_regular_prior_probe_rows Xp (fun t=>z (t+J)) (fun t=>δ (t+J)) g (fun t=>w (t+J))
    (fun t=>α (t+J)) α' θ (fun j=>a j/dot a a) v c gp (fun t=>wp _) (fun t=>(norm t).2.2.2.1)
    (fun t=>αp _) (fun t i=>(box t i).1) (fun t=>le_of_lt (δp _)) (fun t=>zp _) cp (fun t i=>(box t i).2.1) eqA eqB DL VL
    (fun i=>by obtain ⟨N,H⟩ := room i;exact ⟨N,fun t ht=>(H (t+J) (by omega)).2⟩)
  refine ⟨g,gp,gSmall,?_,?_,D,dL,dR⟩
  · intro i
    simpa only [Sid] using room0 i
  · intro i j ne
    simpa only [Sid,eqX] using prev i j ne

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

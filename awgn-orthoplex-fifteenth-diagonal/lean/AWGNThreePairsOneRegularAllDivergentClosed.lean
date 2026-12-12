import AWGNTenthActualThreePairsOneRegularBegin
import AWGNOpposedLanesKillReceiver
import AWGNThreePairsOneRegularTwoLanesClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 9500000 in
theorem ThreePairsOneRegularMultiMacroPacket.all_three_divergent_closed {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {A : Fin 3→Fin 2→CentroidBlock m} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : ThreePairsOneRegularMultiMacroPacket base ω v A F y Z s K)
    (ag : ∀ i j,A i j∈base) (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (Fmem : ∀ i,F i∈base) (fi : Function.Injective F) (fd : ∀ i j k,F i≠A j k)
    (az : ∀ i j,ω (A i j)=0)
    (l : Fin 3→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (EI : CoordinateIndependent (fun i=>v (A i 1))) (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (all : ∀ i,(P.pk i).weight=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (ai : ∀ i,Function.Injective (A i))
    (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0)))
    (DE0 : ∀ i,dot (v (A i 0)) (v D)=0)
    (pairOr : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0) :
    ∃ r t k : Fin 3,r≠t ∧ k≠r ∧ k≠t ∧ ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∃ α : Nat→Fin 4→R,∃ β : Nat→Fin 3→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      (∀ t i,0<β t i) ∧ (∀ t,finSum (β t)=1) ∧
      HasTargetDotEdges (2+f) (fun t0=>Fin.addCases (m:=2)
        (Fin.cases (coordinates (fun i=>Z (σ t0) (Fin.addCases (m:=2) (n:=2) (motive:=fun _=>CentroidBlock m) (A r) (A t) i)) (α t0))
          (fun _ : Fin 1=>coordinates (fun i=>Z (σ t0) (appendReservedOwner (A k) D i)) (β t0)))
        (fun i=>Z (σ t0) (F i))) := by
  let E := fun i=>v (A i 1)
  let pick : Fin 3→Sigma (fun _ : Fin 3=>Fin 2) := fun i=>⟨i,1⟩
  let pk := fun i=>simplex_covering_from_opposite_pair_five (P.pk i) (P.c i) (P.op i)
  let L : Fin (3+f)→Fin (n+5)→R := Fin.addCases (fun i=>(P.pk i).val) y
  let g : Fin (3+f)→R := Fin.addCases (fun i=>(P.pk i).weight) (fun _ : Fin f=>1)
  let U := fun t i=>coordinates (fun j=>Z t (A i j)) ((P.pk i).α t)
  let Pr := fun t i=>orthogonalResidual (fun j=>P.W t ((P.pk i).p j)) ((P.pk i).h t) (U t i)
  let Raw : Nat→Fin (3+f)→Fin (n+5)→R := fun t=>Fin.addCases (U t) (fun i=>Z t (F i))
  let Proj : Nat→Fin (3+f)→Fin (n+5)→R := fun t=>Fin.addCases (Pr t) (fun i=>Z t (F i))
  let s0 : Nat→Fin (3+f)→R := fun t=>Fin.addCases
    (fun i=>compactSiteWeight (fun _ : Fin 1=>Pr t i) 0) (fun _ : Fin f=>1)
  obtain ⟨Q,_,_,Dx,LW,LE,Pol,_,NZ,Rel⟩ := simplex_family_compact_halfplane_geometry_five
    (fun _ : Fin 3=>2) P.W P.W0 P.WL Z P.o (fun D=>D∈base) A ag dis F Fmem fi fd s K P.H P.Q P.Sa P.Ga
    P.frame ω v az l lp lz pick EI D dg dz dp da df DE id (fun t=>Nat.lt_succ_self t) pk y P.yf P.iw P.iv
  let Head := joinVectors P.W0 E
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D0 (dg0 : D0∈base) i : dot (P.W0 i) (v D0)=0 := geo.2.1 _ dg0 _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg0) i
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 EI
    (fun i j=>norm _ (ag j 1) i)
  have normal X (xw : ∀ i,dot (P.W0 i) X=0) (xe : ∀ i,dot (E i) X=0) j : dot (Head j) X=0 :=
    Fin.addCases (m:=n) (n:=3) (motive:=fun j=>dot (Head j) X=0)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using xw a)
      (fun b=>by simpa only [Head,joinVectors,Fin.addCases_right] using xe b) j
  have LN i : ∀ j,dot (Head j) (L i)=0 := normal _ (fun j=>LW j i) (fun j=>LE j i)
  have dn := normal (v D) (norm _ dg) DE
  have dp' i : dot (v D) (L i)≤0 := by have H := Pol i; rwa [Dx] at H
  have wp t i : 0≤s0 t i := Fin.addCases (motive:=fun i=>0≤s0 t i)
    (fun a=>by simpa only [s0,Fin.addCases_left] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>Pr t a) 0))
    (fun _=>by simp only [s0,Fin.addCases_right];grind only) i
  have wg i : RealConverges (fun t=>s0 t i) (g i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>s0 t i) (g i))
      (fun a=>by simpa only [s0,g,Fin.addCases_left,id] using (P.pk a).weightL)
      (fun _=>by simpa only [s0,g,Fin.addCases_right] using limit_const (1:R)) i
  have vl i j : RealConverges (fun t=>s0 t i*Proj t i j) (L i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s0 t i*Proj t i j) (L i j)) ?_ ?_ i
    · intro a
      simpa only [s0,Proj,L,Fin.addCases_left,id] using (P.pk a).valL j
    · intro a
      simpa only [s0,Proj,L,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using P.yf a j
  have polar i j (ne : i≠j) (z : g i=0) : dot (L i) (L j)≤0 :=
    normalized_relative_pair_score_nonpositive (fun t=>dot (Raw t i) (Raw t j)) (fun t=>Proj t i) (fun t=>Proj t j)
      (fun t=>s0 t i) (fun t=>s0 t j) K (g i) (g j) (L i) (L j) (Rel i j ne) (fun t=>wp t i) (fun t=>wp t j)
      (wg i) (wg j) (by rw [z,AwgnFieldToolkit.zero_mul]) (vl i) (vl j)
  let J (i : Fin 3) := Fin.castAdd f i
  have ji : Function.Injective J := fun _ _ h=>Fin.ext (congrArg (fun x : Fin (3+f)=>x.val) h)
  have gJ i : g (J i)=0 := by simpa only [g,J,Fin.addCases_left] using all i
  have positive i (z : g i=0) : 0<dot (L i) (L i) := by
    have nn := AwgnFieldProjection.dot_self_nonneg (L i)
    obtain ⟨j,h⟩ := NZ i z
    have hz : dot (L i) (L i)≠0 := fun e=>h (AwgnFieldProjection.dot_self_eq_zero (L i) e j)
    grind only
  let a := L (J 0)
  let b := L (J 1)
  let c := L (J 2)
  have pr i j (ne : i≠j) : dot (L (J i)) (L (J j))≤0 := polar _ _ (fun h=>ne (ji h)) (gJ i)
  have pos i : 0<dot (L (J i)) (L (J i)) := positive _ (gJ i)
  have de i : dot (L (J i)) (v D)≤0 := by rw [dot_comm];exact dp' _
  have make (r t k : Fin 3) (rt : r≠t) (kr : k≠r) (kt : k≠t)
      (ab : OpposedNormalRays (L (J r)) (L (J t)))
      (cd : OpposedNormalRays (L (J k)) (v D)) :
    ∃ r t k : Fin 3,r≠t ∧ k≠r ∧ k≠t ∧ ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∃ α : Nat→Fin 4→R,∃ β : Nat→Fin 3→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      (∀ t i,0<β t i) ∧ (∀ t,finSum (β t)=1) ∧
      HasTargetDotEdges (2+f) (fun t0=>Fin.addCases (m:=2)
        (Fin.cases (coordinates (fun i=>Z (σ t0) (Fin.addCases (m:=2) (n:=2) (motive:=fun _=>CentroidBlock m) (A r) (A t) i)) (α t0))
          (fun _ : Fin 1=>coordinates (fun i=>Z (σ t0) (appendReservedOwner (A k) D i)) (β t0)))
        (fun i=>Z (σ t0) (F i))) := by
    obtain ⟨q,qp,qe⟩ := ab
    have rd : dot (L (J r)) (v D)=0 :=
      pair_opposite_polar_zero _ _ _ q qp qe (dp' _) (dp' _)
    have td : dot (L (J t)) (v D)=0 := by
      have e : L (J t)=(fun j=>(-q)*L (J r) j) := funext (fun j=>by rw [qe];grind only)
      rw [e,dot_scale_left_real,rd,AwgnFieldToolkit.mul_zero]
    have ko : OpposedNormalRays (v D) (L (J k)) := opposed_normal_rays_swap _ _ cd
    have yz i : y i=(fun _=>0) := by
      let e := Fin.natAdd 3 i
      have ne j : J j≠e := by
        intro h
        have P := congrArg (fun x : Fin (3+f)=>x.val) h
        change j.val=3+i.val at P
        have N:=j.isLt
        omega
      have ortj j : dot (L e) (L (J j))≤0 := by
        rw [dot_comm]
        exact polar _ _ (ne j) (gJ j)
      have H := opposed_lanes_kill_normal_receiver Head HI (L (J r)) (L (J t)) (v D) (L (J k)) (L e)
        (LN _) dn (pos r) dp rd ⟨q,qp,qe⟩ ko (LN e) (ortj r) (ortj t)
        (by rw [dot_comm];exact dp' e) (ortj k)
      simpa only [L,e,Fin.addCases_right] using H
    have qorth i : dot (v (A i 1)) (P.pk t).val=0 := by
      have H : dot (v (A i 1)) (pk t).val=0 := by simpa only [pick,J,Fin.addCases_left] using LE i (J t)
      exact H
    have td' : dot (P.pk t).val (v D)=0 := by simpa only [L,J,Fin.addCases_left] using td
    have ab' : OpposedNormalRays (P.pk r).val (P.pk t).val :=
      ⟨q,qp,fun j=>by simpa only [L,J,Fin.addCases_left] using qe j⟩
    have ko' : OpposedNormalRays (v D) (P.pk k).val := by
      obtain ⟨c,p,e⟩ := ko
      exact ⟨c,p,fun j=>by simpa only [L,J,Fin.addCases_left] using e j⟩
    obtain ⟨σ,ss,α,β,αp,αm,βp,βm,edges⟩ := P.two_opposed_lanes_closed K0 sp ag ai dis Fmem fd az ep l lp lz
      D dg dz dp da df EI DE DE0 pairOr r t k rt kr kt (all r) (all t) (all k) ab' ko' qorth td' yz
    exact ⟨r,t,k,rt,kr,kt,σ,ss,α,β,αp,αm,βp,βm,edges⟩
  rcases four_nonacute_normal_rays_split_oppositely Head HI a b c (v D)
    (LN _) (LN _) (LN _) dn (pos 0) (pos 1) (pos 2) dp
    (pr 0 1 (by decide)) (pr 0 2 (by decide)) (pr 1 2 (by decide)) (de 0) (de 1) (de 2)
    with ⟨A,B,_⟩|⟨A,B,_⟩|⟨A,B,_⟩
  · exact make 0 1 2 (by decide) (by decide) (by decide) A B
  · exact make 0 2 1 (by decide) (by decide) (by decide) A B
  · exact make 1 2 0 (by decide) (by decide) (by decide) A B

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

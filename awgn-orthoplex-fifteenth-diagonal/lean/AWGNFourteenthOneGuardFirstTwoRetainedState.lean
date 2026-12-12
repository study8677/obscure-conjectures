import AWGNFourteenthLowOneGuardInitialActivationSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_first_two_retained_state {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (d l : Fin B.b) (gl : dot (v (B.D d)) (v (B.D l))=0)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (anti : ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let T := fun i : Fin (B.k j)=>v (B.A j i.succ)
    let U := fun i : Fin (B.k k)=>v (B.A k i.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    ∃ _L : LowOneGuardInitialActivationSevenResidual B i j d P y,
      (∀ u l,B.A k u≠B.activatesOneSites i d l) ∧ CoordinateIndependent Q ∧
      (∀ a b,dot (P.W0 a) (Q b)=0) ∧ (∀ u a,dot (Q u) (y a)=0) ∧
      (∀ u,dot (Q u) (P.cov j).pk.val=0) ∧ (∀ u,dot (Q u) (P.cov k).pk.val=0) ∧ (∀ u,dot (Q u) (v (B.D l))=0) := by
  intro T U E Q
  obtain ⟨L⟩ := B.low_one_guard_initial_activation i j ij d P iz r rp anti K0 sp y yl
  obtain ⟨L'⟩ := B.low_one_guard_initial_activation i k ik d P iz r rp anti K0 sp y yl
  let D := joinVectors T U
  have Di : CoordinateIndependent D := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent j) (B.tail_independent k) (fun a b=>B.ao j k jk a.succ b.succ)
  have EiD a b : dot (E a) (D b)=0 :=
    Fin.addCases (motive:=fun b=>dot (E a) (D b)=0)
      (fun b=>by simpa only [D,T,joinVectors,Fin.addCases_left] using L.pTail a b.succ)
      (fun b=>by simpa only [D,U,joinVectors,Fin.addCases_right] using L'.pTail a b.succ) b
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ L.pInd Di EiD
  let good := fun D=>D∈base
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have norm D (dg : good D) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have Dnorm a b : dot (P.W0 a) (D b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (D b)=0)
      (fun b=>by simpa only [D,T,joinVectors,Fin.addCases_left] using norm _ (B.am j b.succ) a)
      (fun b=>by simpa only [D,U,joinVectors,Fin.addCases_right] using norm _ (B.am k b.succ) a) b
  let sel : Fin (B.k j+B.k k)→Sigma (fun a : Fin B.q=>Fin (B.k a+1)) :=
    Fin.addCases (motive:=fun _=>Sigma (fun a : Fin B.q=>Fin (B.k a+1)))
      (fun u=>⟨j,u.succ⟩) (fun u=>⟨k,u.succ⟩)
  have dsel b : D b=v (B.A (sel b).1 (sel b).2) := by
    refine Fin.addCases (motive:=fun b=>D b=v (B.A (sel b).1 (sel b).2)) ?_ ?_ b
    · intro b
      rw [show sel (Fin.castAdd (B.k k) b)=⟨j,b.succ⟩ from Fin.addCases_left b]
      simp only [D,T,joinVectors,Fin.addCases_left]
    · intro b
      rw [show sel (Fin.natAdd (B.k j) b)=⟨k,b.succ⟩ from Fin.addCases_right b]
      simp only [D,U,joinVectors,Fin.addCases_right]
  have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    sel id (fun t=>Nat.lt_succ_self t) (fun l=>(P.cov l).pk) y yl P.iw P.iv
  have hd b k : dot (D b) (P.cov k).pk.val=0 := by
    rw [dsel]
    simpa only [Fin.addCases_left] using G.2.1 b (Fin.castAdd f k)
  have Dy b k : dot (D b) (y k)=0 := by
    rw [dsel]
    simpa only [Fin.addCases_right] using G.2.1 b (Fin.natAdd B.q k)
  refine ⟨L,L'.jdis,qi,?_,?_,?_,?_,?_⟩
  · intro a b
    exact Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using L.pW a b)
      (fun b=>by simpa only [Q,D,joinVectors,Fin.addCases_right] using Dnorm a b) b
  · intro b k
    exact Fin.addCases (motive:=fun b=>dot (Q b) (y k)=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using L.pY b k)
      (fun b=>by simpa only [Q,D,joinVectors,Fin.addCases_right] using Dy b k) b
  · intro b
    exact Fin.addCases (motive:=fun b=>dot (Q b) (P.cov j).pk.val=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using L.pJ b)
      (fun b=>by simpa only [Q,D,joinVectors,Fin.addCases_right] using hd b j) b
  · intro b
    exact Fin.addCases (motive:=fun b=>dot (Q b) (P.cov k).pk.val=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using L'.pJ b)
      (fun b=>by simpa only [Q,D,joinVectors,Fin.addCases_right] using hd b k) b

  · intro u
    refine Fin.addCases (motive:=fun u=>dot (Q u) (v (B.D l))=0) ?_ ?_ u
    · intro u
      change dot (joinVectors E D (Fin.castAdd (B.k j+B.k k) u)) (v (B.D l))=0
      rw [joinVectors,Fin.addCases_left]
      exact Fin.addCases (motive:=fun u=>dot (E u) (v (B.D l))=0)
        (fun u=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i u.succ l)
        (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using gl) u
    · intro u
      change dot (joinVectors E D (Fin.natAdd (B.k i+1) u)) (v (B.D l))=0
      rw [joinVectors,Fin.addCases_right]
      exact Fin.addCases (motive:=fun u=>dot (D u) (v (B.D l))=0)
        (fun u=>by simpa only [D,T,joinVectors,Fin.addCases_left] using B.ed j u.succ l)
        (fun u=>by simpa only [D,U,joinVectors,Fin.addCases_right] using B.ed k u.succ l) u

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"

import AWGNTenthActualFourPairsEnergy
import AWGNPhysicalCenteredSimplexPacketSevenResidual
import AWGNFourteenthActualFivePairsOneRegularBeginSevenResidual
import AWGNEighthThreeCompactRays
import AWGNSingleUnusedPolarRay
import AWGNIndependentOrthogonalCons
import AWGNFourNonacuteNormalRays

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 9500000 in
theorem FivePairsOneRegularMultiMacroPacketSevenResidual.opposed_pair_halfplane {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {A : Fin 5→Fin 2→CentroidBlock m} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FivePairsOneRegularMultiMacroPacketSevenResidual base ω v A F y Z s K)
    (ag : ∀ i j,A i j∈base) (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (Fmem : ∀ i,F i∈base) (fi : Function.Injective F) (fd : ∀ i j k,F i≠A j k)
    (az : ∀ i j,ω (A i j)=0)
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (EI : CoordinateIndependent (fun i=>v (A i 1))) (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (r t : Fin 5)
    (rz : (P.pk r).weight=0) (tz : (P.pk t).weight=0)
    (ab : OpposedNormalRays (P.pk t).val (P.pk r).val) :
    let q := (P.pk t).val
    0<dot q q ∧ (∀ i,dot (v (A i 1)) q=0) ∧ dot q (v D)=0 ∧
    (∀ x : Fin (n+7)→R,(∀ i,dot (P.W0 i) x=0)→
      (∀ i,dot (v (A i 1)) x=0)→dot q x=0→dot x (v D)≤0→
      ∃ c:R,0≤c ∧ ∀ j,x j= -(c*v D j)) ∧
    (∀ k,k≠r→k≠t→∃ c:R,0≤c ∧ ∀ j,(P.pk k).val j= -(c*v D j)) ∧
    (∀ i,∃ c:R,0≤c ∧ ∀ j,y i j= -(c*v D j)) := by
  let E := fun i=>v (A i 1)
  let pick : Fin 5→Sigma (fun _ : Fin 5=>Fin 2) := fun i=>⟨i,1⟩
  let pk := fun i=>simplex_covering_from_opposite_pair_sevenResidual (P.pk i) (P.c i) (P.op i)
  let L : Fin (5+f)→Fin (n+7)→R := Fin.addCases (fun i=>(P.pk i).val) y
  let g : Fin (5+f)→R := Fin.addCases (fun i=>(P.pk i).weight) (fun _ : Fin f=>1)
  let U := fun t i=>coordinates (fun j=>Z t (A i j)) ((P.pk i).α t)
  let Pr := fun t i=>orthogonalResidual (fun j=>P.W t ((P.pk i).p j)) ((P.pk i).h t) (U t i)
  let Raw : Nat→Fin (5+f)→Fin (n+7)→R := fun t=>Fin.addCases (U t) (fun i=>Z t (F i))
  let Proj : Nat→Fin (5+f)→Fin (n+7)→R := fun t=>Fin.addCases (Pr t) (fun i=>Z t (F i))
  let s0 : Nat→Fin (5+f)→R := fun t=>Fin.addCases
    (fun i=>compactSiteWeight (fun _ : Fin 1=>Pr t i) 0) (fun _ : Fin f=>1)
  obtain ⟨Q,_,_,Dx,LW,LE,Pol,_,NZ,Rel⟩ := simplex_family_compact_halfplane_geometry_sevenResidual
    (fun _ : Fin 5=>2) P.W P.W0 P.WL Z P.o (fun D=>D∈base) A ag dis F Fmem fi fd s K P.H P.Q P.Sa P.Ga
    P.frame ω v az l lp lz pick EI D dg dz dp da df DE id (fun t=>Nat.lt_succ_self t) pk y P.yf P.iw P.iv
  let Head := joinVectors P.W0 E
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D0 (dg0 : D0∈base) i : dot (P.W0 i) (v D0)=0 := geo.2.1 _ dg0 _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg0) i
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 EI
    (fun i j=>norm _ (ag j 1) i)
  have normal X (xw : ∀ i,dot (P.W0 i) X=0) (xe : ∀ i,dot (E i) X=0) j : dot (Head j) X=0 :=
    Fin.addCases (m:=n) (n:=5) (motive:=fun j=>dot (Head j) X=0)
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
  let a := Fin.castAdd f r
  let b := Fin.castAdd f t
  have az : g a=0 := by simpa only [g,a,Fin.addCases_left] using rz
  have bz : g b=0 := by simpa only [g,b,Fin.addCases_left] using tz
  have positive i (z : g i=0) : 0<dot (L i) (L i) := by
    have nn := AwgnFieldProjection.dot_self_nonneg (L i)
    obtain ⟨j,h⟩ := NZ i z
    have hz : dot (L i) (L i)≠0 := fun e=>h (AwgnFieldProjection.dot_self_eq_zero (L i) e j)
    grind only
  let e := v D
  let q := L b
  have abL : OpposedNormalRays q (L a) := by simpa only [a,b,L,Fin.addCases_left,q] using ab
  obtain ⟨u,up,anti⟩ := abL
  have qP : 0<dot q q := positive b bz
  have qD : dot q e=0 := pair_opposite_polar_zero e q (L a) u up anti (dp' b) (dp' a)
  let QD : Fin 2→Fin (n+7)→R := Fin.cases q (fun _ : Fin 1=>e)
  have QDI : CoordinateIndependent QD := independent_orthogonal_cons q _ qP
    (one_row_independent_of_positive e dp) (fun _=>qD)
  have qdn i j : dot (Head i) (QD j)=0 :=
    Fin.cases (motive:=fun j=>dot (Head i) (QD j)=0) (LN b i) (fun _=>dn i) j
  have qdp (i : Fin 2) : 0<dot (QD i) (QD i) :=
    Fin.cases (motive:=fun i=>0<dot (QD i) (QD i)) qP (fun _=>dp) i
  have qdo (i j : Fin 2) (ne : i≠j) : dot (QD i) (QD j)=0 := by
    have small : ∀ a : Fin 2,a=0∨a=1 := by decide
    rcases small i with h|h <;> rcases small j with z|z <;> subst i <;> subst j
    · exact False.elim (ne rfl)
    · exact qD
    · exact (dot_comm _ _).trans qD
    · exact False.elim (ne rfl)
  have ray x (xw : ∀ i,dot (P.W0 i) x=0) (xe : ∀ i,dot (E i) x=0)
      (xq : dot q x=0) (xd : dot x e≤0) : ∃ c:R,0≤c ∧ ∀ j,x j= -(c*e j) := by
    have hp : dot (QD (other_polar_label 0)) x≤0 := by
      change dot e x≤0
      rwa [dot_comm]
    exact two_polar_active_perp_negative_inactive_ray Head HI QD QDI qdn qdp qdo 0 x
      (normal x xw xe) xq hp
  have at_index (i : Fin (5+f)) (ia : a≠i) (ib : b≠i) :
      ∃ c:R,0≤c ∧ ∀ j,L i j= -(c*e j) := by
    have xq := pair_opposite_polar_zero (L i) q (L a) u up anti
      (by rw [dot_comm];exact polar b i ib bz) (by rw [dot_comm];exact polar a i ia az)
    apply ray (L i) (fun j=>LW j i) (fun j=>LE j i) xq
    rw [dot_comm];exact dp' i
  have qeq : q=(P.pk t).val := by simp only [q,b,L,Fin.addCases_left]
  have QE (i : Fin 5) : dot (v (A i 1)) q=0 := by
    rw [qeq]
    have H := LE i b
    simp only [pick,b,Fin.addCases_left] at H
    exact H
  have ray' := ray
  rw [qeq] at qP QE qD ray'
  refine ⟨qP,QE,qD,ray',?_,?_⟩
  · intro k kr kt
    let z := Fin.castAdd f k
    have ka : a≠z := fun h=>kr (Fin.ext (congrArg (fun v : Fin (5+f)=>v.val) h.symm))
    have kb : b≠z := fun h=>kt (Fin.ext (congrArg (fun v : Fin (5+f)=>v.val) h.symm))
    simpa only [z,L,Fin.addCases_left] using at_index z ka kb
  · intro i
    let z := Fin.natAdd 5 i
    have ne (j : Fin 5) : Fin.castAdd f j≠z := by
      intro h
      have V := congrArg (fun u : Fin (5+f)=>u.val) h
      change j.val=5+i.val at V
      have J := j.isLt
      omega
    simpa only [z,L,Fin.addCases_right] using at_index z (ne r) (ne t)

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

import AWGNFourteenthActualFivePairsOneRegularBeginSevenResidual
import AWGNEighthThreeCompactRays

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 9500000 in
theorem FivePairsOneRegularMultiMacroPacketSevenResidual.normal_routes {m n f : Nat}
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
    (EI : CoordinateIndependent (fun i=>v (A i 1))) (DE : ∀ i,dot (v (A i 1)) (v D)=0) :
    ∃ r t : Fin 5,r≠t ∧ (P.pk r).weight=0 ∧ (P.pk t).weight=0 ∧
      let p := (P.pk r).val
      let q := (P.pk t).val
      let e := v D
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) ∨
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*e j=0) ∨
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*q j+b*e j=0) ∨
      (∃ c d:R,0<c ∧ 0<d ∧ (∀ j,p j= -(c*q j+d*e j)) ∧
        CoordinateIndependent (Fin.cases q (fun _ : Fin 1=>e)) ∧
        (∀ i,i≠r→i≠t→0<(P.pk i).weight ∧ (P.pk i).val=(fun _=>0)) ∧ (∀ i,y i=(fun _=>0))) := by
  obtain ⟨r,t,rt,rz,tz⟩ := P.two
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
  have ab : a≠b := fun h=>rt (Fin.ext (congrArg (fun x : Fin (5+f)=>x.val) h))
  have az : g a=0 := by simpa only [g,a,Fin.addCases_left] using rz
  have bz : g b=0 := by simpa only [g,b,Fin.addCases_left] using tz
  have positive i (z : g i=0) : 0<dot (L i) (L i) := by
    have nn := AwgnFieldProjection.dot_self_nonneg (L i)
    obtain ⟨j,h⟩ := NZ i z
    have hz : dot (L i) (L i)≠0 := fun e=>h (AwgnFieldProjection.dot_self_eq_zero (L i) e j)
    grind only
  have pr : dot (L a) (L b)≤0 := polar a b ab az
  have pd : dot (L a) (v D)≤0 := by rw [dot_comm];exact dp' a
  have qd : dot (L b) (v D)≤0 := by rw [dot_comm];exact dp' b
  refine ⟨r,t,rt,rz,tz,?_⟩
  rcases three_nonacute_compact_rays_in_normal_plane Head HI (L a) (L b) (v D) (LN a) (LN b) dn
    (positive a az) (positive b bz) dp pr pd qd with h|h|h|⟨c,d,cp,dpos,rel,I,zero⟩
  · exact Or.inl (by simpa only [a,b,L,Fin.addCases_left] using h)
  · exact Or.inr (Or.inl (by simpa only [a,L,Fin.addCases_left] using h))
  · exact Or.inr (Or.inr (Or.inl (by simpa only [b,L,Fin.addCases_left] using h)))
  · refine Or.inr (Or.inr (Or.inr ⟨c,d,cp,dpos,?_,?_,?_,?_⟩))
    · simpa only [a,b,L,Fin.addCases_left] using rel
    · simpa only [L,b,Fin.addCases_left] using I
    · intro i ir it
      let k := Fin.castAdd f i
      have ka : a≠k := fun e=>ir (Fin.ext (congrArg (fun x : Fin (5+f)=>x.val) e.symm))
      have kb : b≠k := fun e=>it (Fin.ext (congrArg (fun x : Fin (5+f)=>x.val) e.symm))
      have H := zero (L k) (LN k) (polar a k ka az) (polar b k kb bz) (dp' k)
      have nn := (P.pk i).weight0
      have h : (P.pk i).weight≠0 := by
        intro e
        have Z : g k=0 := by simpa only [g,k,Fin.addCases_left] using e
        obtain ⟨j,nz⟩ := NZ k Z
        exact nz (congrFun H j)
      refine ⟨by grind only,?_⟩
      simpa only [L,k,Fin.addCases_left] using H
    · intro i
      let k := Fin.natAdd 5 i
      have ne (j : Fin 5) : Fin.castAdd f j≠k := by
        intro h
        have E := congrArg (fun i : Fin (5+f)=>i.val) h
        change j.val=5+i.val at E
        have H := j.isLt
        omega
      have H := zero (L k) (LN k) (polar a k (ne r) az) (polar b k (ne t) bz) (dp' k)
      simpa only [L,k,Fin.addCases_right] using H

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

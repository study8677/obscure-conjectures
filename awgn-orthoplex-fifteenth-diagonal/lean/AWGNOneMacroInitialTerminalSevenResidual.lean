import AWGNOneMacroHistorySolveSevenResidual
import AWGNOneSimplexBoundedGuardDropSevenResidual
import AWGNOneSimplexIndependentDivergenceDropSevenResidual
import AWGNDensitySimplexCover
import AWGNTargetDotEdgesInjectiveLift

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem one_block_edges_front_casesSevenResidual {d f k : Nat} (U : Nat→Fin d→R) (F : Nat→Fin f→Fin d→R)
    (E : HasTargetDotEdges k (fun t=>Fin.addCases (m:=1) (fun _=>U t) (F t))) :
    HasTargetDotEdges k (fun t=>Fin.cases (U t) (F t)) := by
  let q : Fin (1+f)→Fin (f+1) := Fin.cast (by omega)
  have qi : Function.Injective q := fun i j h=>Fin.ext (congrArg (fun i : Fin (f+1)=>i.val) h)
  have e t i : Fin.cases (motive:=fun _=>Fin d→R) (U t) (F t) (q i)=Fin.addCases (m:=1) (motive:=fun _=>Fin d→R) (fun _=>U t) (F t) i := by
    refine Fin.addCases (motive:=fun i=>Fin.cases (motive:=fun _=>Fin d→R) (U t) (F t) (q i)=Fin.addCases (m:=1) (motive:=fun _=>Fin d→R) (fun _=>U t) (F t) i) ?_ ?_ i
    · intro i
      obtain rfl : i=0 := Subsingleton.elim _ _
      have h : q (Fin.castAdd f (0:Fin 1))=0 := Fin.ext rfl
      rw [h,Fin.cases_zero,Fin.addCases_left]
    · intro i
      have h : q (Fin.natAdd 1 i)=i.succ := Fin.ext (by change 1+i.val=i.val+1;omega)
      rw [h,Fin.cases_succ,Fin.addCases_right]
  exact target_dot_edges_injective_lift _ q qi (by simpa only [e] using E)

set_option maxHeartbeats 29000000 in
theorem one_simplex_any_regular_guards_terminalSevenResidual {m n f a b d : Nat} (size : a+d+b=7)
    (base : List (CentroidBlock m)) (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j)
    (D : Fin b→CentroidBlock m) (dg : ∀ i,D i∈base) (di : Function.Injective D)
    (da : ∀ i j,D i≠A j) (df : ∀ i j,D i≠F j)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (az : ∀ i,ω (A i)=0) (dz : ∀ i,ω (D i)=0)
    (l : Fin (a+1)→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun j=>v (A j)) l=(fun _=>0))
    (EI : CoordinateIndependent (fun i : Fin a=>v (A i.succ))) (DI : CoordinateIndependent (fun i=>v (D i)))
    (eD : ∀ i j,dot (v (A i)) (v (D j))=0)
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (pk : DensitySimplexCover W W0 Z o (fun D=>D∈base) s K S A v l id)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    OneMacroTerminalSevenResidual base Z F ((1+f)-d) := by
  let p := pk.pk
  let good := fun D=>D∈base
  let U := fun t=>coordinates (fun j=>Z t (A j)) (p.α t)
  let P := fun t=>orthogonalResidual (fun i=>W t (p.p i)) (p.h t) (U t)
  let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let V := fun i=>v (D i)
  have idS : StrictSteps id := fun t=>Nat.lt_succ_self t
  by_cases wp : 0<p.weight
  · have E := one_bounded_simplex_drop_regular_guardsSevenResidual size W W0 WL Z o good A ag F fg fi fa D dg da df
      s K H Q S G fr ω v az dz l lp lz EI DI eD off p wp y yl iw iv
    exact Or.inl ⟨⟨id,idS,a+1,A,by omega,ag,fa,p.α,(fun t i=>le_of_lt (p.ap t i)),p.am,
      one_block_edges_front_casesSevenResidual U (fun t i=>Z t (F i)) E⟩⟩
  · have wz : p.weight=0 := by have H := p.weight0;grind only
    have qL : RealConverges q 0 := by simpa only [q,P,U,id,wz] using p.weightL
    have xL j : RealConverges (fun t=>q t*P t j) (p.val j) := p.valL j
    have xnz : ∃ j,p.val j≠0 := physical_covering_val_nonzero_of_weight_zero p wz
    have xD i : dot (V i) p.val≤0 := by
      rw [dot_comm]
      exact normalized_relative_pair_score_nonpositive _ P (fun t=>Z t (D i)) q (fun t=>inv t (D i))
        K 0 0 p.val (V i) (covering_simplex_external_relative p _ (dg i) (da i))
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
        qL (by simpa only [dz] using iw _ (dg i)) (by rw [AwgnFieldToolkit.zero_mul]) xL (iv _ (dg i))
    rcases one_divergent_macro_independent_or_negative_guard_span V DI off p.val xnz xD with J|⟨c,c0,rep,act,sep⟩
    · right
      cases d with
      | zero =>
        exfalso
        let E := fun i : Fin a=>v (A i.succ)
        let D' := joinVectors (fun _ : Fin 1=>p.val) V
        let head := joinVectors W0 E
        have g := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
        have norm D (dg : good D) i : dot (W0 i) (v D)=0 := g.2.1 _ dg _ _
          (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ dg) i
        have HI : CoordinateIndependent head :=
          AwgnFieldProjection.independent_orthogonal_join _ _ g.1 EI (fun i j=>norm _ (ag j.succ) i)
        have HN i k : dot (head i) (D' k)=0 := by
          refine Fin.addCases (motive:=fun k=>dot (head i) (D' k)=0) ?_ ?_ k
          · intro i'
            obtain rfl : i'=0 := Subsingleton.elim _ _
            rw [show D' (Fin.castAdd b (0:Fin 1))=p.val from Fin.addCases_left 0]
            exact Fin.addCases (motive:=fun i=>dot (head i) p.val=0)
              (fun i=>by simpa only [head,joinVectors,Fin.addCases_left] using p.Wval i)
              (fun i=>by simpa only [head,E,joinVectors,Fin.addCases_right] using p.Aval i.succ) i
          · intro k
            have ee : D' (Fin.natAdd 1 k)=V k := Fin.addCases_right k
            rw [ee]
            exact Fin.addCases (motive:=fun i=>dot (head i) (V k)=0)
              (fun i=>by simpa only [head,joinVectors,Fin.addCases_left] using norm _ (dg k) i)
              (fun i=>by simpa only [head,E,joinVectors,Fin.addCases_right] using eD i.succ k) i
        have all := AwgnFieldProjection.independent_orthogonal_join head D' HI J HN
        have impossible := AwgnFieldProjection.ambient_dimension_bound _ all
        omega
      | succ d =>
        have sz : a+d+(1+b)=7 := by omega
        have E := one_divergent_simplex_drop_independent_regular_joinSevenResidual sz W W0 WL Z o good A ag F fg fi fa D dg da df
          s K H Q S G fr ω v az dz l lp lz EI eD off p wz J y yl iw iv
        exact ⟨id,idS,by simpa only [id,show 1+f-(d+1)=f-d by omega] using E⟩
    · obtain ⟨k,b',sz,kp,take,stay,ti,si,tp,zc,dis,ce⟩ := finite_guard_support_partition V c c0 act
      let T := fun i=>D (take i)
      let D' := fun i=>D (stay i)
      let A' : Fin ((a+1)+k)→CentroidBlock m := Fin.addCases A T
      let E := fun i : Fin a=>v (A i.succ)
      let E' := joinVectors E (fun i=>v (T i))
      have Vi : CoordinateIndependent (fun i=>v (T i)) :=
        independent_injective_owner_subframe _ DI take (fun _ _ e=>ti e)
      have Ei : CoordinateIndependent E' :=
        AwgnFieldProjection.independent_orthogonal_join _ _ EI Vi (fun i j=>eD i.succ (take j))
      have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
      have norm C (cg : good C) i : dot (W0 i) (v C)=0 := geom.2.1 _ cg _ _
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ cg) i
      have eW i j : dot (W0 i) (E' j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E' j)=0)
        (fun j=>by simpa only [E',E,joinVectors,Fin.addCases_left] using norm _ (ag j.succ) i)
        (fun j=>by simpa only [E',joinVectors,Fin.addCases_right] using norm _ (dg (take j)) i) j
      have tA i : ∀ j,T i≠A j := da (take i)
      have Ai : Function.Injective A' := fin_join_injective_disjoint _ _ ai (fun _ _ h=>ti (di h)) (fun i j=>Ne.symm (tA j i))
      have Ag i : A' i∈base := Fin.addCases (motive:=fun i=>A' i∈base)
        (fun i=>by simpa only [A',Fin.addCases_left] using ag i)
        (fun i=>by simpa only [A',Fin.addCases_right] using dg (take i)) i
      have cRep : p.val=(fun j=> -(coordinates (fun i=>v (T i)) (fun i=>c (take i)) j)) := by
        rw [rep]
        change _=(fun j=> -(coordinates (fun i=>V (take i)) (fun i=>c (take i)) j))
        rw [ce]
      obtain ⟨RA⟩ := pk.centered WL fr ag wz lp lm lz (fun i=>iv _ (ag i))
      obtain ⟨stage⟩ := physical_simplex_first_regular_activation W W0 geom.1 WL Z o good s K H Q S G fr
        K0 sp A T ag (fun i=>dg (take i)) Ai v p wz RA 0 (fun i : Fin a=>i.succ) (fun i=>c (take i)) tp cRep Ei eW
        (fun i=>iv _ (dg (take i))) (fun i=>by simpa only [T,dz (take i)] using iw _ (dg (take i))) tA
      have fA i : ∀ j,F i≠A' j := Fin.addCases
        (motive:=fun j=>F i≠A' j) (fun j=>by simpa only [A',Fin.addCases_left] using fa i j)
        (fun j=>by simpa only [A',Fin.addCases_right] using Ne.symm (df (take j) i))
      have dA i : ∀ j,D' i≠A' j := Fin.addCases
        (motive:=fun j=>D' i≠A' j) (fun j=>by simpa only [A',Fin.addCases_left] using da (stay i) j)
        (fun j=>by simpa only [A',Fin.addCases_right] using (fun h=>dis j i (di h).symm : D' i≠T j))
      have eD' i j : dot (E' i) (v (D' j))=0 := Fin.addCases (motive:=fun i=>dot (E' i) (v (D' j))=0)
        (fun i=>by simpa only [E',E,joinVectors,Fin.addCases_left] using eD i.succ (stay j))
        (fun i=>by simpa only [E',joinVectors,Fin.addCases_right] using (dot_comm _ _).trans (sep _ _ (zc j) (tp i))) i
      have ypol i j : dot (V i) (y j)≤0 := projected_polar_from_diverging_anchor
        (fun t=>Z t (D i)) (fun t=>Z t (F j)) (fun t=>inv t (D i)) _ _ K
        (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [dz] using iw _ (dg i))
        (iv _ (dg i)) (yl j) (fun t=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (dg i) (fg j) (df i j))
      have yB i : dot (y i) p.val≤0 := by
        rw [dot_comm]
        exact normalized_relative_pair_score_nonpositive _ P (fun t=>Z t (F i)) q (fun _=>1) K 0 1 p.val (y i)
          (covering_simplex_external_relative p _ (fg i) (fa i)) (fun _=>le_of_lt (compact_weight_positive _ _))
          (fun _=>by grind only) qL (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) xL
          (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using yl i j)
      have yE i j : dot (E' i) (y j)=0 := by
        refine Fin.addCases (motive:=fun i=>dot (E' i) (y j)=0) ?_ ?_ i
        · intro i
          have h := positive_dependency_polar_is_orthogonal (fun i=>v (A i)) l lp lz (y j) ?_ i.succ
          · simpa only [E',E,joinVectors,Fin.addCases_left] using h
          · intro i
            exact projected_polar_from_diverging_anchor (fun t=>Z t (A i)) (fun t=>Z t (F j)) (fun t=>inv t (A i)) _ _ K
              (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [az] using iw _ (ag i))
              (iv _ (ag i)) (yl j) (fun t=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (ag i) (fg j) (Ne.symm (fa j i)))
        · intro i
          have T := polar_guard_blocks_every_positive_coordinate V c (y j) p.val c0 rep (fun k=>ypol k j) (yB j) (take i) (tp i)
          simpa only [E',joinVectors,Fin.addCases_right] using T
      let L : OneMacroHistoryStateSevenResidual base W W0 Z o s K H Q S G fr ω v F y d b' :=
        ⟨(a+1)+k,a+k,by omega,A',E',D',by omega,Ag,Ai,fA,(fun i=>dg (stay i)),(fun _ _ h=>si (di h)),
          dA,(fun i=>df (stay i)),(fun i=>dz (stay i)),Ei,eW,eD',yE,
          independent_injective_owner_subframe _ DI stay (fun _ _ e=>si e),
          (fun i j ne=>off (stay i) (stay j) (fun e=>ne (si e))),stage⟩
      exact OneMacroHistoryStateSevenResidual.solve WL iv iw K0 sp fg yl b' L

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

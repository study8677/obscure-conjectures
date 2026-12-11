import AWGNHistoryPreparedSingleSpareTerminalSixResidual
import AWGNTenthLowTriplePositiveTerminalSixResidual
import AWGNDualSimplexSingletonPhysicalCalibrated
import AWGNTenthLastTwoSupportRoutesSixResidual
import AWGNSecondRetuneFromActualRates
import AWGNPairRegularLastLabelOrder

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 53000000 in
theorem TenthLowFamilyLabelsSixResidual.two_three_tail_macros_one_guard_with_spare_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=2) (hh : h=7)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (d l : Fin B.b) (ij : i≠j) (dl : d≠l)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r q : R) (rp : 0<r) (qp : 0<q) (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+q*v (B.D d) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) := by
  classical
  let p := fun u=>(P.cov u).pk
  let good := fun D=>D∈base
  let A := B.A i
  let C := B.A j
  let D := B.D d
  let D' := B.D l
  let e := B.k i+B.k j
  let tails : Fin e→Fin (n+6)→R := joinVectors (fun u : Fin (B.k i)=>v (A u.succ)) (fun u : Fin (B.k j)=>v (C u.succ))
  let pick : Fin e→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) := Fin.addCases
    (motive:=fun _=>Sigma (fun u : Fin B.q=>Fin (B.k u+1))) (fun u=>⟨i,u.succ⟩) (fun u=>⟨j,u.succ⟩)
  let E : Fin (e+1+1)→Fin (n+6)→R := Fin.cases (p j).val (Fin.cases (v D) tails)
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz pick id
    (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have mat u : tails u=v (B.A (pick u).1 (pick u).2) := by
    refine Fin.addCases (motive:=fun u=>tails u=v (B.A (pick u).1 (pick u).2)) ?_ ?_ u
    · intro u
      rw [show pick (Fin.castAdd (B.k j) u)=⟨i,u.succ⟩ from Fin.addCases_left u]
      simp only [tails,joinVectors,Fin.addCases_left,A]
    · intro u
      rw [show pick (Fin.natAdd (B.k i) u)=⟨j,u.succ⟩ from Fin.addCases_right u]
      simp only [tails,joinVectors,Fin.addCases_right,C]
  have wTail u a : dot (P.W0 u) (tails a)=0 := by
    rw [mat]
    have H := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
    exact H.2.1 _ (B.am (pick a).1 (pick a).2) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am (pick a).1 (pick a).2)) u
  let inv := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have il : RealConverges inv 0 := B.dz d ▸ P.iw _ (B.dm d)
  let U := fun t l=>coordinates (fun a=>Z t (B.A l a)) ((p l).α t)
  let Q := fun t l=>orthogonalResidual (fun a=>P.W t ((p l).p a)) ((p l).h t) (U t l)
  let w := fun t l=>compactSiteWeight (fun _ : Fin 1=>Q t l) 0
  have mD l (z : (p l).weight=0) : dot (p l).val (v D)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t l) (fun t=>Z t D) (fun t=>w t l) inv K 0 0
      (p l).val (v D) (covering_simplex_external_relative (p l) _ (B.dm d) (B.da d l))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (z ▸ (p l).weightL) il (by rw [AwgnFieldToolkit.zero_mul]) (p l).valL (P.iv _ (B.dm d))
  have mi : dot (p j).val (p i).val≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t j) (fun t=>Q t i) (fun t=>w t j) (fun t=>w t i) K 0 0
      (p j).val (p i).val (covering_simplex_relative_cross (p j) (p i) (B.am i) (B.dis i j ij) P.frame.2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (jz ▸ (p j).weightL) (iz ▸ (p i).weightL) (by rw [AwgnFieldToolkit.zero_mul]) (p j).valL (p i).valL
  have vd : ∃ a,v D a≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun u=>if u=d then 1 else 0
    have Z l : finSum (fun u=>c u*v (B.D u) l)=0 := by
      have H : (fun u=>c u*v (B.D u) l)=(fun _=>0) := by
        funext u;by_cases e : u=d
        · subst u;have e : v D l=0 := Classical.byContradiction (fun h=>no ⟨l,h⟩)
          change c d*v D l=0;rw [e,AwgnFieldToolkit.mul_zero]
        · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [H,AwgnFieldProjection.finSum_zero]
    have E := B.dd c Z d
    simp only [c,ite_true] at E
    grind only
  have AB : CoordinateIndependent (Fin.cases (p j).val (fun _ : Fin 1=>v D)) :=
    positive_nonacute_triple_independent_pair (p i).val (p j).val (v D)
      (physical_covering_val_nonzero_of_weight_zero (p i) iz) (physical_covering_val_nonzero_of_weight_zero (p j) jz) vd
      (mD j jz) mi (by rw [dot_comm]; exact mD i iz) r q rel
  have EI : CoordinateIndependent E := independent_two_then_tail (p j).val (v D) tails AB
    (AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent i) (B.tail_independent j)
      (fun a b=>B.ao i j ij a.succ b.succ))
    (fun u=>by
      rw [dot_comm,mat]
      simpa only [Fin.addCases_left] using geom.2.1 u (Fin.castAdd f j))
    (fun u=>by rw [dot_comm,mat];exact B.ed (pick u).1 (pick u).2 d)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have wD u : dot (P.W0 u) (v D)=0 := geo.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) u
  have ew u a : dot (P.W0 u) (E a)=0 :=
    Fin.cases (motive:=fun a=>dot (P.W0 u) (E a)=0) ((p j).Wval u)
      (Fin.cases (motive:=fun a=>dot (P.W0 u) (E a.succ)=0) (wD u) (wTail u)) a
  let L : Fin 3→Fin (n+6)→R := Fin.cases (p i).val (Fin.cases (p j).val (fun _ : Fin 1=>v D))
  let c : Fin 3→R := Fin.cases 1 (Fin.cases r (fun _ : Fin 1=>q))
  have cz : coordinates L c=(fun _=>0) := by
    funext a
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change 1*(p i).val a+(r*(p j).val a+q*v D a)=0
    have E := rel a
    grind only
  have cp' a : 0<c a := Fin.cases (motive:=fun a=>0<c a) (by change (0:R)<1;grind only)
    (Fin.cases (motive:=fun a=>0<c a.succ) rp (fun _=>qp)) a
  have fy l (z : (p l).weight=0) f : dot (p l).val (y f)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t l) (fun t=>Z t (B.F f)) (fun t=>w t l) (fun _=>1) K 0 1
      (p l).val (y f) (covering_simplex_external_relative (p l) _ (B.fm f) (B.fa f l))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (z ▸ (p l).weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) (p l).valL
      (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using yl f a)
  have dy f : dot (v D) (y f)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t D) (fun t=>Z t (B.F f)) inv _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) il (P.iv _ (B.dm d)) (yl f)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm d) (B.fm f) (B.df d f))
  have Ly a f : dot (L a) (y f)=0 := positive_dependency_polar_is_orthogonal L c cp' cz (y f)
    (fun a=>Fin.cases (motive:=fun a=>dot (L a) (y f)≤0) (fy i iz f)
      (Fin.cases (motive:=fun a=>dot (L a.succ) (y f)≤0) (fy j jz f) (fun _=>dy f)) a) a
  have ey a l : dot (E a) (y l)=0 := Fin.cases (motive:=fun a=>dot (E a) (y l)=0)
    (Ly 1 l) (Fin.cases (motive:=fun a=>dot (E a.succ) (y l)=0) (Ly 2 l) (fun u=>by
      change dot (tails u) (y l)=0
      rw [mat]
      simpa only [Fin.addCases_right] using geom.2.1 u (Fin.natAdd B.q l))) a
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨RB⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  obtain ⟨J0,α0,αp0,αm0,αrate0,αprobe0,g0,cal0,gp0,van0,room0,cRoom0,cL0⟩ :=
    dual_simplex_singleton_physical_calibrated P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G
    K0 P.frame sp A C D (B.am i) (B.am j) (B.dm d) (B.ai i) (B.ai j) (B.dis j i (Ne.symm ij)) (B.da d i) (B.da d j)
    v (p i) (p j) RA RB iz jz r q rp qp rel EI il (P.iv _ (B.dm d))
  let M := entryJoin3 A C (fun _ : Fin 1=>D)
  have Mm u : M u∈base := by
    refine Fin.addCases (motive:=fun u=>M u∈base) ?_ ?_ u
    · intro u
      refine Fin.addCases (motive:=fun u=>M (Fin.castAdd 1 u)∈base) ?_ ?_ u
      · intro u;simpa only [M,entryJoin3_left] using B.am i u
      · intro u;simpa only [M,entryJoin3_middle] using B.am j u
    · intro u;simpa only [M,entryJoin3_right] using B.dm d
  have Mi : Function.Injective M := fin_join_injective_disjoint _ _ (fin_join_injective_disjoint A C (B.ai i) (B.ai j)
    (B.dis i j ij)) (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Fin.addCases (motive:=fun a=>Fin.addCases A C a≠D)
      (fun a=>by simpa only [Fin.addCases_left] using Ne.symm (B.da d i a))
      (fun a=>by simpa only [Fin.addCases_right] using Ne.symm (B.da d j a)) a)
  have Fd l u : B.F l≠M u := by
    refine Fin.addCases (motive:=fun u=>B.F l≠M u) ?_ ?_ u
    · intro u
      refine Fin.addCases (motive:=fun u=>B.F l≠M (Fin.castAdd 1 u)) ?_ ?_ u
      · intro u;simpa only [M,entryJoin3_left] using B.fa l i u
      · intro u;simpa only [M,entryJoin3_middle] using B.fa l j u
    · intro u;simpa only [M,entryJoin3_right] using Ne.symm (B.df d l)
  let V : Fin 1→Fin (n+6)→R := fun _=>v D'
  let wD' := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D') 0
  have vDL : RealConverges wD' 0 := B.dz l ▸ P.iw _ (B.dm l)
  have dm u : D'≠M u := by
    refine Fin.addCases (motive:=fun u=>D'≠M u) ?_ ?_ u
    · intro u
      refine Fin.addCases (motive:=fun u=>D'≠M (Fin.castAdd 1 u)) ?_ ?_ u
      · intro u;simpa only [M,entryJoin3_left] using B.da l i u
      · intro u;simpa only [M,entryJoin3_middle] using B.da l j u
    · intro u;simpa only [M,entryJoin3_right,D'] using (fun e=> (Ne.symm dl) (B.di e) : B.D l≠B.D d)
  have vn' : ∃ a,v D' a≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun u=>if u=l then 1 else 0
    have Z l' : finSum (fun u=>c u*v (B.D u) l')=0 := by
      have H : (fun u=>c u*v (B.D u) l')=(fun _=>0) := by
        funext u;by_cases e : u=l
        · subst u;have e : v D' l'=0 := Classical.byContradiction (fun h=>no ⟨l',h⟩)
          change c l*v D' l'=0;rw [e,AwgnFieldToolkit.mul_zero]
        · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [H,AwgnFieldProjection.finSum_zero]
    have E := B.dd c Z l
    simp only [c,ite_true] at E
    grind only
  have VD : 0<dot (v D') (v D') := by
    obtain ⟨a,hn⟩ := vn'
    have H := AwgnFieldProjection.dot_self_nonneg (v D')
    apply Classical.byContradiction
    intro no
    exact hn (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  have VI : CoordinateIndependent V := one_row_independent_of_positive _ VD
  have mD' k (z : (p k).weight=0) : dot (p k).val (v D')≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t k) (fun t=>Z t D') (fun t=>w t k) wD' K 0 0
      (p k).val (v D') (covering_simplex_external_relative (p k) _ (B.dm l) (B.da l k))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (z ▸ (p k).weightL) vDL (by rw [AwgnFieldToolkit.zero_mul]) (p k).valL (P.iv _ (B.dm l))
  have Lv a : dot (L a) (v D')=0 := positive_dependency_polar_is_orthogonal L c cp' cz (v D')
    (fun a=>Fin.cases (motive:=fun a=>dot (L a) (v D')≤0) (mD' i iz)
      (Fin.cases (motive:=fun a=>dot (L a.succ) (v D')≤0) (mD' j jz) (fun _=>B.doff d l dl)) a) a
  have E_D a : dot (E a) (v D')=0 := Fin.cases (motive:=fun a=>dot (E a) (v D')=0)
    (Lv 1) (Fin.cases (motive:=fun a=>dot (E a.succ) (v D')=0) (Lv 2) (fun u=>by
      change dot (tails u) (v D')=0
      rw [mat]
      exact B.ed (pick u).1 (pick u).2 l)) a
  let τ := fun t=>t+J0
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J0
  have size := B.two_tail_count hq i j ij
  have census := B.height_count
  have dim : (e+1+1)+0+1=6 := by dsimp [e];omega
  have terminal := history_prepared_single_spare_terminalSixResidual (budget:=0) P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G
    P.frame P.iw P.iv M (by omega) Mm Mi D' (B.dm l) dm (B.dz l) B.F B.fm Fd (B.df l)
    E EI ew E_D VI y yl ey sp dim τ ts α0 αp0 αm0 αrate0 αprobe0 g0 cal0 gp0 van0 room0 cRoom0 cL0
  simpa only [Nat.sub_zero,Nat.add_comm 1 f] using terminal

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

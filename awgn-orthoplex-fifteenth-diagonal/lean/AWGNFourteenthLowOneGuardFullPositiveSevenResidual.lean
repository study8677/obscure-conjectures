import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNOneMacroHistorySolveSevenResidual
import AWGNTenthLowTriplePositiveTerminal
import AWGNDualSimplexSingletonPhysicalReady
import AWGNPairRegularLastLabelOrder

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def FourteenthLowFamilyLabelsSevenResidual.one_guard_full_positive {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) : Prop :=
    B.b=1 ∧ ∃ (i j : Fin B.q) (d : Fin B.b),i≠j ∧
      (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      ∃ r q : R,0<r ∧ 0<q ∧ ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+q*v (B.D d) a=0


set_option maxHeartbeats 29000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_full_positive_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=1) (small : h≤8)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (d : Fin B.b) (ij : i≠j)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r q : R) (rp : 0<r) (qp : 0<q) (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+q*v (B.D d) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSevenResidual base Z B.F (f+h-7) := by
  classical
  let p := fun u=>(P.cov u).pk
  let good := fun D=>D∈base
  let A := B.A i
  let C := B.A j
  let D := B.D d
  let e := B.k i+B.k j
  let tails : Fin e→Fin (n+7)→R := joinVectors (fun u : Fin (B.k i)=>v (A u.succ)) (fun u : Fin (B.k j)=>v (C u.succ))
  let pick : Fin e→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) := Fin.addCases
    (motive:=fun _=>Sigma (fun u : Fin B.q=>Fin (B.k u+1))) (fun u=>⟨i,u.succ⟩) (fun u=>⟨j,u.succ⟩)
  let E : Fin (e+1+1)→Fin (n+7)→R := Fin.cases (p j).val (Fin.cases (v D) tails)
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
  let L : Fin 3→Fin (n+7)→R := Fin.cases (p i).val (Fin.cases (p j).val (fun _ : Fin 1=>v D))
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
  obtain ⟨J,α,αp,αm,αrate,αprobe⟩ := dual_simplex_singleton_physical_ready P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G
    K0 P.frame A C D (B.am i) (B.am j) (B.dm d) (B.ai i) (B.ai j) (B.dis j i (Ne.symm ij)) (B.da d i) (B.da d j)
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
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let LL := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H τ ts
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  let d' := 7-(e+2)
  have co := B.two_tail_count hq i j ij
  have hsize := B.height_count
  have eqs : (e+1+1)+d'=7 := by dsimp [e,d'];omega
  have key : (1+f)-d'=f+h-7 := by dsimp [d',e];omega
  have res := prepared_single_merge_no_guards_terminalSevenResidual fr ω v B.F y M (by omega) Mm Mi B.fm Fd
    (fun i j=>LL _ _ (yl i j)) E EI ew ey eqs (fun i j=>LL _ _ (P.WL i j)) (fun t=>sp (τ t))
    (fun D h=>LL _ _ (P.iw D h)) (fun D h j=>LL _ _ (P.iv D h j)) α αp αm αrate αprobe
  rw [key] at res
  rcases res with ⟨⟨out⟩⟩|⟨δ,ds,score⟩
  · exact Or.inl ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
      out.a,out.A,out.apos,out.ag,out.fa,out.θ,out.tp,out.tm,out.score⟩⟩
  · exact Or.inr ⟨fun t=>τ (δ t),strict_steps_compose_sequences τ δ ts ds,score⟩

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

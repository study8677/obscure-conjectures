import AWGNCodimTwoThreeDivergenceRoutes
import AWGNTwelfthPureRankFourSupportRoutes
import AWGNRankFourPositiveTriplePolarZero
import AWGNSimplexFamilyCompactHalfplaneGeometryFiveSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 23000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_four_one_guard_routes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=4) (hb : B.b=1)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l) (dep : B.dependent P)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let d : Fin B.b := Fin.cast hb.symm (0:Fin 1)
    let D := v (B.D d)
    let p := fun i=>(P.cov i).pk
    0<dot D D ∧ (∀ i,dot D (p i).val≤0) ∧ (∀ j,dot D (y j)≤0) ∧
    ((∃ i j,i≠j ∧ (p i).weight=0 ∧ (p j).weight=0 ∧ PositivePairCancellation (p i).val (p j).val) ∨
    (∃ i,(p i).weight=0 ∧ PositivePairCancellation (p i).val D) ∨
    (∃ i j,i≠j ∧ (p i).weight=0 ∧ (p j).weight=0 ∧ PositiveTripleCancellation (p i).val (p j).val D ∧
      CoordinateIndependent (Fin.cases (p j).val (fun _ : Fin 1=>D)) ∧
      (∀ k,k≠i→k≠j→0<(p k).weight ∧ (p k).val=(fun _=>0)) ∧ (∀ k,y k=(fun _=>0)))) := by
  intro d D p
  classical
  let good := fun D=>D∈base
  let R0 := fun i : Fin 4=>B.pick (Fin.cast ha.symm i)
  let E := fun i=>v (B.A (R0 i).1 (R0 i).2)
  have ei : CoordinateIndependent E := independent_rows_cast ha.symm _ B.ei
  have dp : 0<dot D D := by

    have I := B.dd
    let c : Fin B.b→R := fun _=>1
    have nz : ∃ a,D a≠0 := by
      apply Classical.byContradiction
      intro bad
      have z a : D a=0 := by
        apply Classical.byContradiction
        exact fun he=>bad ⟨a,he⟩
      have G (j : Fin B.b) : j=d := Fin.ext (by have e:=j.isLt;have f:=d.isLt;omega)
      have Z a : coordinates (fun i=>v (B.D i)) c a=0 := by
        change AwgnFieldProjection.finSum (fun i=>c i*v (B.D i) a)=0
        have S : (fun i=>c i*v (B.D i) a)=(fun _=>0) := by
          funext i
          rw [G i]
          change (1:R)*D a=0
          rw [z,AwgnFieldToolkit.mul_zero]
        rw [S,AwgnFieldProjection.finSum_zero]
      have C := I c Z d
      change (1:R)=0 at C
      grind only
    have H := AwgnFieldProjection.dot_self_nonneg D
    apply Classical.byContradiction
    intro neg
    obtain ⟨a,ne⟩ := nz
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  obtain ⟨Q,_,_,Dq,hW,hE,hD,_,_,_⟩ := simplex_family_compact_halfplane_geometry_fiveSixResidual
    (fun i=>B.k i+1) P.W P.W0 P.WL Z P.o good B.A B.am B.dis B.F B.fm B.fi B.fa
    s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz R0 ei (B.D d) (B.dm d) (B.dz d) dp
    (B.da d) (B.df d) (fun i=>B.ed (R0 i).1 (R0 i).2 d) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  let lim : Fin (B.q+f)→Fin (n+6)→R := Fin.addCases (fun i=>(p i).val) y
  have pol i : dot D (lim i)≤0 := by rw [←Dq i];exact hD i
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have ew i j : dot (P.W0 i) (E j)=0 := geo.2.1 _ (B.am (R0 j).1 (R0 j).2) _ _
      (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am (R0 j).1 (R0 j).2)) i
  have dw i : dot (P.W0 i) D=0 := geo.2.1 _ (B.dm d) _ _
      (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) i
  have de i : dot (E i) D=0 := B.ed (R0 i).1 (R0 i).2 d
  let W := joinVectors P.W0 E
  have wi : CoordinateIndependent W := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 ei ew
  have orth x (a : ∀ i,dot (P.W0 i) x=0) (b : ∀ i,dot (E i) x=0) j : dot (W j) x=0 :=
    Fin.addCases (motive:=fun j=>dot (W j) x=0)
      (fun i=>by simpa only [W,joinVectors,Fin.addCases_left] using a i)
      (fun i=>by simpa only [W,joinVectors,Fin.addCases_right] using b i) j
  have lnW i j : dot (P.W0 j) (lim i)=0 := hW j i
  have lnE i j : dot (E j) (lim i)=0 := hE j i
  let U := fun t i=>coordinates (fun u=>Z t (B.A i u)) ((p i).α t)
  let Pr := fun t i=>orthogonalResidual (fun u=>P.W t ((p i).p u)) ((p i).h t) (U t i)
  let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>Pr t i) 0
  have nc i j (ne : i≠j) (iz : (p i).weight=0) : dot (p i).val (p j).val≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Pr t i) (fun t=>Pr t j)
      (fun t=>w t i) (fun t=>w t j) K 0 (p j).weight (p i).val (p j).val
      (covering_simplex_relative_cross (p i) (p j) (B.am j) (B.dis j i (Ne.symm ne)) P.frame.2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (iz ▸ (p i).weightL) (p j).weightL (by rw [AwgnFieldToolkit.zero_mul]) (p i).valL (p j).valL
  have ny i j (iz : (p i).weight=0) : dot (p i).val (y j)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Pr t i) (fun t=>Z t (B.F j))
      (fun t=>w t i) (fun _=>1) K 0 1 (p i).val (y j)
      (covering_simplex_external_relative (p i) _ (B.fm j) (B.fa j i))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (iz ▸ (p i).weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      (p i).valL (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using yl j a)
  have cP i (iz : (p i).weight=0) : 0<dot (p i).val (p i).val := by
    have K := AwgnFieldProjection.dot_self_nonneg (p i).val
    apply Classical.byContradiction
    intro h
    obtain ⟨a,ne⟩ := physical_covering_val_nonzero_of_weight_zero (p i) iz
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  have di i : dot D (p i).val≤0 := by simpa only [lim,Fin.addCases_left] using pol (Fin.castAdd f i)
  have dy i : dot D (y i)≤0 := by simpa only [lim,Fin.addCases_right] using pol (Fin.natAdd B.q i)
  have mW i : ∀ j,dot (W j) (p i).val=0 := orth _ (p i).Wval
    (fun j=>by simpa only [lim,Fin.addCases_left] using lnE (Fin.castAdd f i) j)
  refine ⟨dp,di,dy,?_⟩
  by_cases two : ∃ i j,i≠j ∧ (p i).weight=0 ∧ (p j).weight=0
  · obtain ⟨i,j,ij,iz,jz⟩ := two
    rcases orthogonal_normal_triple_cancellation_routes (n:=n+4) W wi (p i).val (p j).val D
      (mW i) (mW j) (orth _ dw de) (cP i iz) (cP j jz) dp (nc i j ij iz)
      (by rw [dot_comm];exact di i) (by rw [dot_comm];exact di j) with op|op|op|tri
    · exact Or.inl ⟨i,j,ij,iz,jz,op⟩
    · exact Or.inr (Or.inl ⟨i,iz,op⟩)
    · exact Or.inr (Or.inl ⟨j,jz,op⟩)
    · let V : Fin 3→Fin (n+6)→R := Fin.cases (p i).val (Fin.cases (p j).val (fun _=>D))
      have nW a : ∀ t,dot (P.W0 t) (V a)=0 := Fin.cases (motive:=fun a=>∀ t,dot (P.W0 t) (V a)=0) (p i).Wval
        (Fin.cases (motive:=fun a=>∀ t,dot (P.W0 t) (V a.succ)=0) (p j).Wval (fun _=>dw)) a
      have nE a : ∀ t,dot (E t) (V a)=0 := Fin.cases (motive:=fun a=>∀ t,dot (E t) (V a)=0)
        (fun t=>by change dot (E t) (p i).val=0;simpa only [lim,Fin.addCases_left] using lnE (Fin.castAdd f i) t)
        (Fin.cases (motive:=fun a=>∀ t,dot (E t) (V a.succ)=0)
          (fun t=>by change dot (E t) (p j).val=0;simpa only [lim,Fin.addCases_left] using lnE (Fin.castAdd f j) t) (fun _=>de)) a
      have nv a : ∃ t,V a t≠0 := Fin.cases (motive:=fun a=>∃ t,V a t≠0)
        (physical_covering_val_nonzero_of_weight_zero (p i) iz) (Fin.cases (motive:=fun a=>∃ t,V a.succ t≠0)
          (physical_covering_val_nonzero_of_weight_zero (p j) jz) (fun _=>by
            apply Classical.byContradiction;intro neg
            have Z : D=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>neg ⟨a,e⟩))
            have T := dp
            rw [Z,AwgnFieldProjection.dot_zero_right] at T
            grind only)) a
      have noff : ∀ a b : Fin 3,a≠b→dot (V a) (V b)≤0 := by
        have ce : ∀ u : Fin 3,u=0 ∨ u=1 ∨ u=2 := by decide
        intro a b ne
        rcases ce a with rfl|rfl|rfl <;> rcases ce b with rfl|rfl|rfl
        all_goals try exact (ne rfl).elim
        · exact nc i j ij iz
        · change dot (p i).val D≤0
          rw [dot_comm];exact di i
        · exact nc j i (Ne.symm ij) jz
        · change dot (p j).val D≤0
          rw [dot_comm];exact di j
        · exact di i
        · exact di j
      have ind : CoordinateIndependent (Fin.cases (p j).val (fun _ : Fin 1=>D)) := by
        obtain ⟨a,b,c,ap,bp,cp,ce⟩ := tri
        have e x : (p i).val x+(b/a)*(p j).val x+(c/a)*D x=0 := by
          have H := awgn_normalize_quad a b c 0 ((p i).val x) ((p j).val x) (D x) 0 ap
            (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using ce x)
          simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using H
        exact positive_nonacute_triple_independent_pair (p i).val (p j).val D (nv 0) (nv 1) (nv 2)
          (noff 1 2 (by decide)) (nc j i (Ne.symm ij) jz) (di i) _ _ e
      let zero := rank_four_positive_triple_polar_zero_six P.W0 E geo.1 ei ew V nW nE nv noff tri
      apply Or.inr; apply Or.inr
      refine ⟨i,j,ij,iz,jz,tri,ind,?_,?_⟩
      · intro k ki kj
        have H := zero (p k).val (p k).Wval (fun t=>by simpa only [lim,Fin.addCases_left] using lnE (Fin.castAdd f k) t)
          (fun a=>Fin.cases (motive:=fun a=>dot (V a) (p k).val≤0) (nc i k (Ne.symm ki) iz)
            (Fin.cases (motive:=fun a=>dot (V a.succ) (p k).val≤0) (nc j k (Ne.symm kj) jz) (fun _=>di k)) a)
        have e : (p k).weight≠0 := by
          intro z
          obtain ⟨l,hl⟩ := physical_covering_val_nonzero_of_weight_zero (p k) z
          exact hl (congrFun H l)
        exact ⟨by have p:=(p k).weight0;grind only,H⟩
      · intro k
        exact zero (y k) (fun t=>by simpa only [lim,Fin.addCases_right] using lnW (Fin.natAdd B.q k) t)
          (fun t=>by simpa only [lim,Fin.addCases_right] using lnE (Fin.natAdd B.q k) t)
          (fun a=>Fin.cases (motive:=fun a=>dot (V a) (y k)≤0) (ny i k iz)
            (Fin.cases (motive:=fun a=>dot (V a.succ) (y k)≤0) (ny j k jz) (fun _=>dy k)) a)
  · obtain ⟨r,I,ii,iz,nd⟩ := dep
    have rle : r≤1 := by
      apply Classical.byContradiction
      intro h
      let i : Fin r := ⟨0,by omega⟩
      let j : Fin r := ⟨1,by omega⟩
      exact two ⟨I i,I j,fun e=>(show i≠j from fun x=>by have k:=congrArg Fin.val x;cases k) (ii e),iz i,iz j⟩
    have re : r=1 := by
      apply Classical.byContradiction
      intro e
      have z : r=0 := by omega
      subst r
      apply nd
      exact AwgnFieldProjection.independent_orthogonal_join _ _ B.dd (fun _ _ j=>Fin.elim0 j) (fun _ j=>Fin.elim0 j)
    subst r
    let i := I 0
    let q : Fin 2→Fin (n+6)→R := Fin.cases D (fun _ : Fin 1=>(p i).val)
    have eq : (joinVectors (fun i=>v (B.D i)) (fun i=>(p (I i)).val))=
        (fun u : Fin (B.b+1)=>q (Fin.cast (by omega) u)) := by
      funext u
      refine Fin.addCases (motive:=fun u=>joinVectors (fun i=>v (B.D i)) (fun i=>(p (I i)).val) u=q (Fin.cast (by omega) u)) ?_ ?_ u
      · intro u
        have ed : u=d := Fin.ext (by have a:=u.isLt;have b:=d.isLt;omega)
        have e : Fin.cast (by omega : B.b+1=2) (Fin.castAdd 1 u)=(0:Fin 2) := Fin.ext (by have H:=u.isLt;change u.val=0;omega)
        rw [joinVectors,Fin.addCases_left,e,ed];rfl
      · intro u
        have u0 : u=(0:Fin 1) := Subsingleton.elim _ _
        subst u
        have e : Fin.cast (by omega : B.b+1=2) (Fin.natAdd B.b (0:Fin 1))=(1:Fin 2) := Fin.ext (by change B.b+0=1;omega)
        simp only [joinVectors,Fin.addCases_right,e,q,i]
        rfl
    have nd' : ¬CoordinateIndependent q := fun hi=>nd (eq.symm ▸ independent_rows_cast (by omega) _ hi)
    have nz (x : Fin (n+6)→R) (p : 0<dot x x) : ∃ u,x u≠0 := by
      apply Classical.byContradiction
      intro ne
      have Q : x=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>ne ⟨a,e⟩))
      rw [Q,AwgnFieldProjection.dot_zero_right] at p
      grind only
    obtain ⟨c,cp,ce⟩ := dependent_nonzero_nonacute_pair_opposed D (p i).val (nz D dp)
      (physical_covering_val_nonzero_of_weight_zero (p i) (iz 0)) (di i) nd'
    exact Or.inr (Or.inl ⟨i,iz 0,c,1,cp,by grind only,fun a=>by have H:=ce a;grind only⟩)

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

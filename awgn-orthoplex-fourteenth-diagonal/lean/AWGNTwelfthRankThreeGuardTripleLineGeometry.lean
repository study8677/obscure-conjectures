import AWGNTwelfthRankThreeGuardTripleCalibrated
import AWGNOnePreparedHeadLastGuardDichotomy
import AWGNGuardFullNormalSpanning

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors finSum)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 15000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_guard_triple_line_geometry {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ik : i≠k) (jk : j≠k)
    (d e : Fin B.b) (de : d≠e)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin 3→Fin (n+6)→R := Fin.cases (P.cov i).pk.val
      (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d)))
    let E : Fin (((B.k i+B.k j)+1)+1)→Fin (n+6)→R := Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
      (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))
    ∃ c : Fin 3→R,(∀ a,0<c a) ∧ coordinates V c=(fun _=>0) ∧
    (∀ u,dot (E u) (v (B.D e))=0) ∧ (∀ u,dot (E u) (P.cov k).pk.val=0) ∧
    (∀ u a,dot (E u) (y a)=0) ∧ dot (v (B.D e)) (P.cov k).pk.val≤0 ∧
    (∀ a,dot (v (B.D e)) (y a)≤0) := by
  intro V E
  let good := fun D=>D∈base
  let p := fun l=>(P.cov l).pk
  let U := fun t l=>coordinates (fun u=>Z t (B.A l u)) ((p l).α t)
  let Q := fun t l=>orthogonalResidual (fun u=>P.W t ((p l).p u)) ((p l).h t) (U t l)
  let w := fun t l=>compactSiteWeight (fun _ : Fin 1=>Q t l) 0
  let g := fun t a=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D a)) 0
  have gL a : RealConverges (fun t=>g t a) 0 := B.dz a ▸ P.iw _ (B.dm a)
  have md l a : dot (p l).val (v (B.D a))≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t l) (fun t=>Z t (B.D a))
      (fun t=>w t l) (fun t=>g t a) K (p l).weight 0 (p l).val (v (B.D a))
      (covering_simplex_external_relative (p l) _ (B.dm a) (B.da a l))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (p l).weightL (gL a) (by rw [AwgnFieldToolkit.mul_zero]) (p l).valL (P.iv _ (B.dm a))
  have dy a l : dot (v (B.D a)) (y l)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (B.D a)) (fun t=>Z t (B.F l))
      (fun t=>g t a) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _)) (gL a) (P.iv _ (B.dm a)) (yl l)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm a) (B.fm l) (B.df a l))
  have mk l (lk : l≠k) (lz : (p l).weight=0) : dot (p l).val (p k).val≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t l) (fun t=>Q t k)
      (fun t=>w t l) (fun t=>w t k) K 0 (p k).weight (p l).val (p k).val
      (covering_simplex_relative_cross (p l) (p k) (B.am k) (B.dis k l (Ne.symm lk)) P.frame.2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (lz ▸ (p l).weightL) (p k).weightL (by rw [AwgnFieldToolkit.zero_mul]) (p l).valL (p k).valL
  have my l (lz : (p l).weight=0) a : dot (p l).val (y a)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t l) (fun t=>Z t (B.F a))
      (fun t=>w t l) (fun _=>1) K 0 1 (p l).val (y a)
      (covering_simplex_external_relative (p l) _ (B.fm a) (B.fa a l))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (lz ▸ (p l).weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) (p l).valL
      (fun u=>by simpa only [Lean.Grind.Semiring.one_mul] using yl a u)
  obtain ⟨a,b,c,ap,bp,cp,t⟩ := tri
  let C : Fin 3→R := Fin.cases a (Fin.cases b (fun _ : Fin 1=>c))
  have Cp l : 0<C l := Fin.cases (motive:=fun l=>0<C l) ap
    (Fin.cases (motive:=fun l=>0<C l.succ) bp (fun _=>cp)) l
  have cz : coordinates V C=(fun _=>0) := by
    funext z
    change finSum (fun i=>C i*V i z)=0
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change a*(p i).val z+(b*(p j).val z+c*v (B.D d) z)=0
    have T := t z
    grind only
  have vc x (pi : dot (p i).val x≤0) (pj : dot (p j).val x≤0) (vd : dot (v (B.D d)) x≤0) l :
      dot (V l) x=0 :=
    positive_dependency_polar_is_orthogonal V C Cp cz x
      (fun u=>Fin.cases (motive:=fun u=>dot (V u) x≤0) pi
        (Fin.cases (motive:=fun u=>dot (V u.succ) x≤0) pj (fun _=>vd)) u) l
  have cvE x (ox : ∀ l,dot (V l) x=0)
      (ti : ∀ u : Fin (B.k i),dot (v (B.A i u.succ)) x=0)
      (tj : ∀ u : Fin (B.k j),dot (v (B.A j u.succ)) x=0) z : dot (E z) x=0 :=
    Fin.cases (motive:=fun z=>dot (E z) x=0) (ox 1)
      (Fin.cases (motive:=fun z=>dot (E z.succ) x=0) (ox 2)
        (fun z=>Fin.addCases (motive:=fun z=>dot (E z.succ.succ) x=0)
          (fun v=>by simpa only [E,Fin.cases_succ,joinVectors,Fin.addCases_left] using ti v)
          (fun v=>by simpa only [E,Fin.cases_succ,joinVectors,Fin.addCases_right] using tj v) z)) z
  let gg := fun l=>simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k l)=>⟨l,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have tk l (u : Fin (B.k l)) : dot (v (B.A l u.succ)) (p k).val=0 := by
    simpa only [Fin.addCases_left] using (gg l).2.1 u (Fin.castAdd f k)
  have ty l a (u : Fin (B.k l)) : dot (v (B.A l u.succ)) (y a)=0 := by
    simpa only [Fin.addCases_right] using (gg l).2.1 u (Fin.natAdd B.q a)
  have ek : dot (v (B.D e)) (p k).val≤0 := by rw [dot_comm];exact md k e
  refine ⟨C,Cp,cz,?_,?_,?_,ek,dy e⟩
  · exact cvE _ (vc _ (md i e) (md j e) (B.doff d e de)) (fun u=>B.ed i u.succ e) (fun u=>B.ed j u.succ e)
  · have dk : dot (v (B.D d)) (p k).val≤0 := by rw [dot_comm];exact md k d
    exact cvE _ (vc _ (mk i ik iz) (mk j jk jz) dk) (tk i) (tk j)
  · exact fun u a=>cvE _ (vc _ (my i iz a) (my j jz a) (dy d a)) (ty i a) (ty j a) u

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"

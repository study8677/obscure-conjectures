import AWGNFourteenthLowPureActiveSupportSevenResidual
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNDualCenteredPhysicalSimplexOpposedRecycledSevenResidual
import AWGNIndependentOrthogonalCons

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def FourteenthLowFamilyLabelsSevenResidual.opposedSites {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) :
    Fin ((B.k i+1)+(B.k j+1))→CentroidBlock m := Fin.addCases (B.A i) (B.A j)

def FourteenthLowFamilyLabelsSevenResidual.opposedProbes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) (g : Fin (n+7)→R) :
    Fin ((B.k i+B.k j)+1)→Fin (n+7)→R := Fin.cases g
      (joinVectors (fun u : Fin (B.k i)=>v (B.A i u.succ)) (fun u : Fin (B.k j)=>v (B.A j u.succ)))

structure FourteenthOpposedInitialBlendSevenResidual {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) where
  J : Nat
  α : Nat→Fin ((B.k i+1)+(B.k j+1))→R
  pos : ∀ t u,0<α t u
  mass : ∀ t,finSum (α t)=1
  inj : Function.Injective (B.opposedSites i j)
  mem : ∀ u,B.opposedSites i j u∈base
  fdis : ∀ k u,B.F k≠B.opposedSites i j u
  pInd : CoordinateIndependent (B.opposedProbes i j (P.cov j).pk.val)
  pW : ∀ w e,dot (P.W0 w) (B.opposedProbes i j (P.cov j).pk.val e)=0
  pY : ∀ e k,dot (B.opposedProbes i j (P.cov j).pk.val e) (y k)=0
  pOther : ∀ e k,k≠i→k≠j→dot (B.opposedProbes i j (P.cov j).pk.val e) (P.cov k).pk.val=0
  rate : ∀ u w,RealConverges (fun t=>s (t+J)*s (t+J)*
    zeroSelfDeficit (fun g=>Z (t+J) (B.opposedSites i j g)) K u w*α t w/α t u) 0
  probe : ∀ t e,dot (B.opposedProbes i j (P.cov j).pk.val e)
    (orthogonalResidual (P.W (t+J)) (P.frame.2.2.2.2.2.2.2.1 (t+J))
      (coordinates (fun u=>Z (t+J) (B.opposedSites i j u)) (α t)))=0
  g : Nat→R
  gp : ∀ t,0<g t
  van : ∀ l,RealConverges (fun t=>g t*(orthogonalResidual (P.W (t+J)) (P.frame.2.2.2.2.2.2.2.1 (t+J))
      (coordinates (fun u=>Z (t+J) (B.opposedSites i j u)) (α t))) l) 0
  room : ∀ u,RealConverges (fun t=>s (t+J)/(g t*α t u)) 0
  Cal : Nat→Fin ((B.k i+B.k j)+1)→Fin ((B.k i+1)+(B.k j+1))→R
  cRoom : ∀ l u,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t l u/(g t*α t u))≤C
  cL : ∀ l u,RealConverges (fun t=>coordinates (fun w=>orthogonalResidual (P.W (t+J))
    (P.frame.2.2.2.2.2.2.2.1 (t+J)) (Z (t+J) (B.opposedSites i j w))) (Cal t l) u)
    (B.opposedProbes i j (P.cov j).pk.val l u)

set_option maxHeartbeats 34000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pair_opposed_initial_blend {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) (ij : i≠j)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp' : ∀ l,(P.cov i).pk.val l+r*(P.cov j).pk.val l=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (FourteenthOpposedInitialBlendSevenResidual B i j P y) := by
  classical
  let A := B.A i
  let C := B.A j
  let pk := fun u=>(P.cov u).pk
  let U : Fin ((B.k i+1)+(B.k j+1))→CentroidBlock m := Fin.addCases A C
  have Ui : Function.Injective U := by
    intro r u eq
    revert eq
    refine Fin.addCases (motive:=fun r=>U r=U u→r=u) ?_ ?_ r
    · intro r
      refine Fin.addCases (motive:=fun u=>U (Fin.castAdd (B.k j+1) r)=U u→Fin.castAdd (B.k j+1) r=u) ?_ ?_ u
      · intro u eq
        exact congrArg _ (B.ai i (by simpa only [U,Fin.addCases_left] using eq))
      · intro u eq
        exact False.elim (B.dis i j ij r u (by simpa only [U,Fin.addCases_left,Fin.addCases_right] using eq))
    · intro r
      refine Fin.addCases (motive:=fun u=>U (Fin.natAdd (B.k i+1) r)=U u→Fin.natAdd (B.k i+1) r=u) ?_ ?_ u
      · intro u eq
        exact False.elim (B.dis j i (Ne.symm ij) r u (by simpa only [U,Fin.addCases_left,Fin.addCases_right] using eq))
      · intro u eq
        exact congrArg _ (B.ai j (by simpa only [U,Fin.addCases_right] using eq))
  have Um u : U u∈base := Fin.addCases (motive:=fun u=>U u∈base)
    (fun u=>by simpa only [U,Fin.addCases_left] using B.am i u)
    (fun u=>by simpa only [U,Fin.addCases_right] using B.am j u) u
  have Fd k u : B.F k≠U u := Fin.addCases (motive:=fun u=>B.F k≠U u)
    (fun u=>by simpa only [U,Fin.addCases_left] using B.fa k i u)
    (fun u=>by simpa only [U,Fin.addCases_right] using B.fa k j u) u
  let e := B.k i+B.k j
  let S : Fin e→Fin (n+7)→R := joinVectors (fun u : Fin (B.k i)=>v (A u.succ))
    (fun u : Fin (B.k j)=>v (C u.succ))
  let E : Fin (e+1)→Fin (n+7)→R := Fin.cases (pk j).val S
  let pick : Fin e→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) := Fin.addCases
    (motive:=fun _=>Sigma (fun u : Fin B.q=>Fin (B.k u+1))) (fun u=>⟨i,u.succ⟩) (fun u=>⟨j,u.succ⟩)
  have pickE u : v (B.A (pick u).1 (pick u).2)=S u := by
    refine Fin.addCases (motive:=fun u=>v (B.A (pick u).1 (pick u).2)=S u) ?_ ?_ u
    · intro u
      rw [show pick (Fin.castAdd (B.k j) u)=⟨i,u.succ⟩ from Fin.addCases_left u]
      simp only [S,joinVectors,Fin.addCases_left,A]
    · intro u
      rw [show pick (Fin.natAdd (B.k i) u)=⟨j,u.succ⟩ from Fin.addCases_right u]
      simp only [S,joinVectors,Fin.addCases_right,C]
  have Si : CoordinateIndependent S := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent i) (B.tail_independent j) (fun a b=>B.ao i j ij a.succ b.succ)
  let good := fun D=>D∈base
  obtain ⟨wGeom,eGeom,_,_⟩ := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz pick id
    (fun t=>Nat.lt_succ_self t) pk y yl P.iw P.iv
  have Wtail u a : dot (P.W0 u) (S a)=0 := by
    rw [←pickE a]
    have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
    exact geom.2.1 _ (B.am (pick a).1 (pick a).2) _ _
      (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am (pick a).1 (pick a).2)) u
  have mtail a : dot (pk j).val (S a)=0 := by
    rw [dot_comm,←pickE a]
    simpa only [Fin.addCases_left] using eGeom a (Fin.castAdd f j)
  have ytail a k : dot (S a) (y k)=0 := by
    rw [←pickE a]
    simpa only [Fin.addCases_right] using eGeom a (Fin.natAdd B.q k)
  have mpos : 0<dot (pk j).val (pk j).val := by
    obtain ⟨a,nz⟩ := physical_covering_val_nonzero_of_weight_zero (pk j) jz
    have H := AwgnFieldProjection.dot_self_nonneg (pk j).val
    apply Classical.byContradiction
    intro F
    exact nz (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  have EI : CoordinateIndependent E := independent_orthogonal_cons (pk j).val S mpos Si mtail
  have EW u g : dot (P.W0 u) (E g)=0 :=
    Fin.cases (motive:=fun g=>dot (P.W0 u) (E g)=0) ((pk j).Wval u) (Wtail u) g
  have my (l : Fin B.q) (wz : (pk l).weight=0) (k : Fin f) : dot (pk l).val (y k)≤0 := by
    let raw := fun t=>coordinates (fun q=>Z t (B.A l q)) ((pk l).α t)
    let pr := fun t=>orthogonalResidual (fun q=>P.W t ((pk l).p q)) ((pk l).h t) (raw t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
    exact normalized_relative_pair_score_nonpositive _ pr (fun t=>Z t (B.F k)) w (fun _=>1) K 0 1
      (pk l).val (y k) (covering_simplex_external_relative (pk l) _ (B.fm k) (B.fa k l))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (by simpa only [wz,id] using (pk l).weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      (pk l).valL (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using yl k a)
  have rayY k : dot (pk j).val (y k)=0 := by
    have EA : (pk i).val=(fun a=>(-r)*(pk j).val a) := by funext a;have J:=opp' a;grind only
    have m := my i iz k
    rw [EA,dot_scale_left_real] at m
    have q := my j jz k
    have eq : r*(-dot (pk j).val (y k))=(-r)*dot (pk j).val (y k) := by grind only
    have mm : r*(-dot (pk j).val (y k))≤r*0 := by rwa [eq,AwgnFieldToolkit.mul_zero]
    have G := positive_scale_le_cancel rp mm
    grind only
  have EY g k : dot (E g) (y k)=0 :=
    Fin.cases (motive:=fun g=>dot (E g) (y k)=0) (rayY k) (fun a=>ytail a k) g
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨RB⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  obtain ⟨J,α,g,Cal,gp,αp,αm,αrate,αprobe,gL,sr,CR,CL⟩ :=
    dual_centered_physical_simplex_opposed_recycled_sevenResidual P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G K0 sp P.frame
      A C (B.am i) (B.am j) Ui v (pk i) (pk j) RA RB r rp opp' iz jz EI
  have pOther e k (ki : k≠i) (kj : k≠j) : dot (E e) (pk k).val=0 := by
    have pol l (lk : l≠k) (wz : (pk l).weight=0) : dot (pk l).val (pk k).val≤0 := by
      let U := fun t u=>coordinates (fun q=>Z t (B.A u q)) ((pk u).α t)
      let Pr := fun t u=>orthogonalResidual (fun q=>P.W t ((pk u).p q)) ((pk u).h t) (U t u)
      let w := fun t u=>compactSiteWeight (fun _ : Fin 1=>Pr t u) 0
      exact normalized_relative_pair_score_nonpositive _ (fun t=>Pr t l) (fun t=>Pr t k)
        (fun t=>w t l) (fun t=>w t k) K 0 (pk k).weight (pk l).val (pk k).val
        (covering_simplex_relative_cross (pk l) (pk k) (B.am k) (B.dis k l (Ne.symm lk)) P.frame.2.1)
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
        (by simpa only [wz,id] using (pk l).weightL) (pk k).weightL (by rw [AwgnFieldToolkit.zero_mul])
        (pk l).valL (pk k).valL
    have ray : dot (pk j).val (pk k).val=0 := by
      have EA : (pk i).val=(fun a=>(-r)*(pk j).val a) := by funext a;have J:=opp' a;grind only
      have O := pol i (Ne.symm ki) iz
      rw [EA,dot_scale_left_real] at O
      have P := pol j (Ne.symm kj) jz
      have eq : r*(-dot (pk j).val (pk k).val)=(-r)*dot (pk j).val (pk k).val := by grind only
      have mm : r*(-dot (pk j).val (pk k).val)≤r*0 := by rwa [eq,AwgnFieldToolkit.mul_zero]
      have G := positive_scale_le_cancel rp mm
      grind only
    exact Fin.cases (motive:=fun e=>dot (E e) (pk k).val=0) ray (fun l=>by
      change dot (S l) (pk k).val=0
      rw [←pickE l]
      simpa only [Fin.addCases_left] using eGeom l (Fin.castAdd f k)) e
  exact ⟨⟨J,α,αp,αm,Ui,Um,Fd,EI,EW,EY,pOther,αrate,αprobe,g,gp,gL,sr,Cal,CR,CL⟩⟩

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

import AWGNFourteenthFourPairOpposedFullOnly
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 17000000 in
theorem RankFourOpposedFamilyPacketSeven.full_secondary_canonical
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h}
    {i j : Fin B.q} {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {I : Fin 2→Fin B.q}
    (R₀ : RankFourOpposedFamilyPacketSeven H I) (res : R₀.FullActiveCircuit) :
    let p := fun u=>(P.cov (I u)).pk
    R₀.Ω=0 ∧ (∀ k,(p k).weight=0) ∧
    ∃ x y' : R,0<x ∧ 0<y' ∧
      (∀ a,R₀.x a+x*(p 0).val a+y'*(p 1).val a=0) ∧
      CoordinateIndependent (fun i=>(p i).val) ∧
      (∀ i j,dot (p i).val (y j)=0) := by
  classical
  rcases res with ⟨rel,a,J,c,three,lo,hi,Ji,jz,cp,cz,bas,ort,full,act⟩
  subst a
  let p := fun i=>(P.cov (I i)).pk
  let g : Fin ((2+f)+1)→R := Fin.cases R₀.Ω (Fin.addCases (fun i=>(p i).weight) (fun _ : Fin f=>1))
  let V : Fin ((2+f)+1)→Fin (n+7)→R := Fin.cases R₀.x (Fin.addCases (fun i=>(p i).val) y)
  let loc : Fin 3→Fin ((2+f)+1) := Fin.cases 0 (fun i=>(Fin.castAdd f i).succ)
  let tag : Fin ((2+f)+1)→Fin 3 := Fin.cases 0 (Fin.addCases (fun i : Fin 2=>i.succ) (fun _ : Fin f=>0))
  have ts a : loc (tag (J a))=J a := by
    have h : g (J a)=0 := jz a
    revert h
    refine Fin.cases (motive:=fun b=>g b=0→loc (tag b)=b) (fun _=>rfl) ?_ (J a)
    intro b
    refine Fin.addCases (motive:=fun b=>g b.succ=0→loc (tag b.succ)=b.succ) ?_ ?_ b
    · intro b _
      simp only [tag,loc,Fin.cases_succ,Fin.addCases_left]
    · intro b h
      simp only [g,Fin.cases_succ,Fin.addCases_right] at h
      grind only
  have tj : Function.Injective (fun a=>tag (J a)) := by
    intro a b h
    apply Ji
    exact (ts a).symm.trans ((congrArg loc h).trans (ts b))
  have onto := fin_self_injection_surjective _ tj
  have reach k : ∃ a,J a=loc k := by
    obtain ⟨a,e⟩ := onto k
    exact ⟨a,(ts a).symm.trans (congrArg loc e)⟩
  let back k := Classical.choose (reach k)
  have he k : J (back k)=loc k := Classical.choose_spec (reach k)
  have li : Function.Injective loc := by
    intro a b h
    have hs k : tag (loc k)=k := Fin.cases (motive:=fun k=>tag (loc k)=k) rfl
      (fun k=>by simp only [loc,tag,Fin.cases_succ,Fin.addCases_left]) k
    exact (hs a).symm.trans ((congrArg tag h).trans (hs b))
  have bI : Function.Injective back := fun a b h=>li ((he a).symm.trans ((congrArg J h).trans (he b)))
  obtain ⟨d,dp,dz,db⟩ := positive_circuit_reindex (fun i=>V (J i)) c cp cz bas back bI
  have VV : (fun i=>V (J (back i)))=Fin.cases R₀.x (fun i=>(p i).val) := by
    funext a
    rw [he]
    exact Fin.cases (motive:=fun a=>V (loc a)=Fin.cases R₀.x (fun i=>(p i).val) a) rfl
      (fun a=>by simp only [V,loc,Fin.cases_succ,Fin.addCases_left]) a
  have dz' := VV ▸ dz
  have zz a : g (loc a)=0 := by
    have q : g (J (back a))=0 := jz _
    rwa [he] at q
  have r (k : Fin 2) : 0<d k.succ/d 0 := (dual_positive_quantities_nonzero _ _ (dp k.succ) (dp 0)).2.2.2
  have eq b : R₀.x b+(d 1/d 0)*(p 0).val b+(d 2/d 0)*(p 1).val b=0 := by
    have h := congrFun dz' b
    change coordinates (Fin.cases R₀.x (fun i=>(p i).val)) d b=0 at h
    rw [awgn_coordinates_three] at h
    change d 0*R₀.x b+d 1*(p 0).val b+d 2*(p 1).val b=0 at h
    have n := awgn_normalize_quad (d 0) (d 1) (d 2) 0 (R₀.x b) ((p 0).val b) ((p 1).val b) 0 (dp 0)
      (by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using h)
    simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using n
  have ind : CoordinateIndependent (fun i=>(p i).val) := by
    have e : (fun i : Fin 2=>V (J (back i.succ)))=(fun i=>(p i).val) := by
      funext i
      rw [he]
      simp only [V,loc,Fin.cases_succ,Fin.addCases_left]
    exact e ▸ db
  have qY k b : dot (p k).val (y b)=0 := by
    let fin := (Fin.natAdd 2 b).succ
    have avoid a : J a≠fin := by
      intro e
      have h : g (J a)=0 := jz a
      rw [e] at h
      simp only [g,fin,Fin.cases_succ,Fin.addCases_right] at h
      grind only
    have q := ort fin avoid (back k.succ)
    rw [he] at q
    simpa only [V,loc,fin,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right] using q
  exact ⟨zz 0,fun k=>by simpa only [g,loc,Fin.cases_succ,Fin.addCases_left] using zz k.succ,
    d 1/d 0,d 2/d 0,r 0,r 1,eq,ind,qY⟩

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

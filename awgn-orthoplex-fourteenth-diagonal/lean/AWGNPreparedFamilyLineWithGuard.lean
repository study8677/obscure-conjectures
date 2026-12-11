import AWGNCompactNormalDimensionNoGuards
import AWGNPreparedFamilyRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldProjection (CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem prepared_family_line_with_guard {m n f q : Nat}
    (ar : Fin q→Nat) (W : Nat→Fin n→Fin (n+7)→R)
    (Z : Nat→CentroidBlock m→Fin (n+7)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K S : R) (τ : Nat→Nat) (_ts : StrictSteps τ) (sp : ∀ t,0<s (τ t))
    (A : (i : Fin q)→Fin (ar i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (sep : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (α : Nat→(i : Fin q)→Fin (ar i+1)→R)
    (ap : ∀ t i j,0≤α t i j) (am : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K S (A i) (fun t=>α t i))
    (D : CentroidBlock m) (F : Fin f→CentroidBlock m)
    (fg : ∀ j,good (Fin.cases D F j))
    (fa : ∀ i j a,Fin.cases D F i≠A j a)
    (cap : ∀ t i j,i≠j→dot (Z (τ t) (Fin.cases D F i)) (Z (τ t) (Fin.cases D F j))≤K)
    (C : Fin q→Fin (n+7)→R) (g : Fin q→R)
    (Cn : ∀ i,g i=0→∃ j,C i j≠0)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) (y i j))
    (d : Fin (n+7)→R) (dn : ∃ i,d i≠0)
    (dw : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0) 0)
    (dl : ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0*Z (τ t) D i) (d i))
    (N : Fin (n+6)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (CN : ∀ i j,dot (N j) (C i)=0) (yN : ∀ i j,dot (N j) (y i)=0)
    (dN : ∀ j,dot (N j) d=0) :
    let U := fun t i=>coordinates (fun a=>Z (τ t) (A i a)) (α t i)
    let L := fun t i=>orthogonalResidual (fun j=>W (τ t) ((P i).p j)) ((P i).hp t) (U t i)
    let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>L t i) 0
    (∀ i,RealConverges (fun t=>w t i) (g i)) →
    (∀ i j,RealConverges (fun t=>w t i*L t i j) (C i j)) →
    HasTargetDotEdges (q+(f+1)-1) (fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (Fin.cases D F i))) ∨
    ∃ i : Fin q,g i=0 ∧ ∃ r : R,0<r ∧ (∀ a,C i a+r*d a=0) ∧
      (∀ j,j≠i→dot d (C j)=0 ∧ 0<g j ∧ C j=(fun _=>0)) ∧
      (∀ j,dot d (y j)=0 ∧ y j=(fun _=>0)) := by
  intro U L w wl vl
  let raw : Nat→Fin (q+(f+1))→Fin (n+7)→R := fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (Fin.cases D F i))
  let proj : Nat→Fin (q+(f+1))→Fin (n+7)→R := fun t=>Fin.addCases (L t) (fun i=>Z (τ t) (Fin.cases D F i))
  let v : Fin (q+(f+1))→Fin (n+7)→R := Fin.addCases C (Fin.cases d y)
  let weight : Fin (q+(f+1))→R := Fin.addCases g (Fin.cases 0 (fun _ : Fin f=>1))
  let ω : Nat→Fin (q+(f+1))→R := fun t=>Fin.addCases (w t)
    (Fin.cases (compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0) (fun _ : Fin f=>1))
  let guard := Fin.natAdd q (0 : Fin (f+1))
  have ort i j : dot (N j) (v i)=0 :=
    Fin.addCases (motive:=fun i=>dot (N j) (v i)=0)
      (fun i=>by simpa only [v,Fin.addCases_left] using CN i j)
      (fun i=>Fin.cases (motive:=fun i=>dot (N j) (v (Fin.natAdd q i))=0)
        (by simpa only [v,Fin.addCases_right,Fin.cases_zero] using dN j)
        (fun i=>by simpa only [v,Fin.addCases_right,Fin.cases_succ] using yN i j) i) i
  have pos t i : 0<ω t i :=
    Fin.addCases (motive:=fun i=>0<ω t i)
      (fun i=>by simpa only [ω,w,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>L t i) 0)
      (fun i=>Fin.cases (motive:=fun i=>0<ω t (Fin.natAdd q i))
        (by simpa only [ω,Fin.addCases_right,Fin.cases_zero] using compact_weight_positive (fun _ : Fin 1=>Z (τ t) D) 0)
        (fun _=>by simp only [ω,Fin.addCases_right,Fin.cases_succ];grind only) i) i
  have nz i : weight i=0→∃ j,v i j≠0 :=
    Fin.addCases (motive:=fun i=>weight i=0→∃ j,v i j≠0)
      (fun i=>by simpa only [weight,v,Fin.addCases_left] using Cn i)
      (fun i=>Fin.cases (motive:=fun i=>weight (Fin.natAdd q i)=0→∃ j,v (Fin.natAdd q i) j≠0)
        (fun _=>by simpa only [v,Fin.addCases_right,Fin.cases_zero] using dn) (fun _ h=>by simp only [weight,Fin.addCases_right,Fin.cases_succ] at h;grind only) i) i
  have wlim i : RealConverges (fun t=>ω t i) (weight i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t i) (weight i))
      (fun i=>by simpa only [ω,weight,Fin.addCases_left] using wl i)
      (fun i=>Fin.cases (motive:=fun i=>RealConverges (fun t=>ω t (Fin.natAdd q i)) (weight (Fin.natAdd q i)))
        (by simpa only [ω,weight,Fin.addCases_right,Fin.cases_zero] using dw)
        (fun _=>by simpa only [ω,weight,Fin.addCases_right,Fin.cases_succ] using limit_const (1:R)) i) i
  have vlim i j : RealConverges (fun t=>ω t i*proj t i j) (v i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t i*proj t i j) (v i j))
      (fun i=>by simpa only [ω,proj,v,Fin.addCases_left] using vl i j)
      (fun i=>Fin.cases (motive:=fun i=>RealConverges (fun t=>ω t (Fin.natAdd q i)*proj t (Fin.natAdd q i) j)
        (v (Fin.natAdd q i) j)) (by simpa only [ω,proj,v,Fin.addCases_right,Fin.cases_zero] using dl j)
        (fun i=>by simpa only [ω,proj,v,Fin.addCases_right,Fin.cases_succ,Lean.Grind.Semiring.one_mul] using yl i j) i) i
  have rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (raw t i) (raw t j))
      (fun t=>dot (proj t i) (proj t j)) K :=
    prepared_block_family_relative_scores (fun i=>ar i+1) (fun t=>W (τ t)) (fun t=>Z (τ t)) o
      good (fun t=>s (τ t)) K S sp A ag sep α ap am P (Fin.cases D F) fg fa cap
  rcases compact_normal_dimension_no_guards (n:=n+6) (d:=1) N Ni raw proj K ω weight v ort pos nz wlim vlim rel with
    edges|⟨a,I,c,lo,hi,Ii,iz,cp,cz,_,ext,full⟩
  · exact Or.inl edges
  · have ae : a=1 := by omega
    subst a
    have hit : ∃ b,I b=guard := by
      by_cases hit : ∃ b,I b=guard
      · exact hit
      · have p := (full rfl guard (fun b eq=>hit ⟨b,eq⟩)).1
        simp only [weight,guard,Fin.addCases_right,Fin.cases_zero] at p
        grind only
    obtain ⟨b,be⟩ := hit
    let swap : Fin 2→Fin 2 := Fin.cases (omitFamilyIndex b 0) (fun _ : Fin 1=>b)
    have swapI : Function.Injective swap := by
      intro i j e
      have cases : ∀ i : Fin 2,i=0∨i=1 := by decide
      rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl
      · rfl
      · exact False.elim (omitFamilyIndex_not b 0 e)
      · exact False.elim (omitFamilyIndex_not b 0 e.symm)
      · rfl
    have xg : I (swap 1)=guard := be
    have x0 : I (swap 0)≠guard := fun e=>(by decide : (0:Fin 2)≠1) (swapI (Ii (e.trans xg.symm)))
    have classify (i : Fin (q+(f+1))) : weight i=0→i≠guard→∃ j : Fin q,i=Fin.castAdd (f+1) j :=
      Fin.addCases (motive:=fun i=>weight i=0→i≠guard→∃ j : Fin q,i=Fin.castAdd (f+1) j)
        (fun a _ _=>⟨a,rfl⟩)
        (fun a=>Fin.cases (motive:=fun a=>weight (Fin.natAdd q a)=0→Fin.natAdd q a≠guard→_)
          (fun _ ne=>False.elim (ne rfl))
          (fun a h _=>by simp only [weight,Fin.addCases_right,Fin.cases_succ] at h;grind only) a) i
    obtain ⟨j,je⟩ := classify (I (swap 0)) (iz _) x0
    have vc : v (I (swap 0))=C j := by simp only [je,v,Fin.addCases_left]
    have vd : v (I (swap 1))=d := by simp only [xg,guard,v,Fin.addCases_right,Fin.cases_zero]
    have rev (i : Fin 2) : ∃ j,i=swap j := by
      have surj : ∀ a b : Fin 2,a≠b→∀ i,i=a∨i=b := by decide
      rcases surj (swap 0) (swap 1) (fun e=>(by decide : (0:Fin 2)≠1) (swapI e)) i with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    have only x (hj : Fin.castAdd (f+1) j≠x) (hg : guard≠x) i : I i≠x := by
      obtain ⟨z,hz⟩ := rev i
      rw [hz]
      rcases (by decide : ∀ z : Fin 2,z=0∨z=1) z with rfl|rfl
      · exact fun h=>hj (je.symm.trans h)
      · exact fun h=>hg (xg.symm.trans h)
    have eq := congrFun cz
    have coeff1 : ∀ k,v (I 0) k+(c 1/c 0)*v (I 1) k=0 := by
      intro k
      have e := eq k
      change finSum (fun i=>c i*v (I i) k)=0 at e
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at e
      change c 0*v (I 0) k+c 1*v (I 1) k=0 at e
      have n : c 0≠0 := by have h:=cp 0;grind only
      have ec := AwgnFieldToolkit.div_mul_cancel (a:=c 1) n
      have ec' := AwgnFieldToolkit.div_mul_cancel (a:=1) n
      have x : (v (I 0) k+(c 1/c 0)*v (I 1) k)*c 0=0 := by grind only
      have y := congrArg (fun q:R=>q*(1/c 0)) x
      grind only
    have route : ∃ r : R,0<r ∧ ∀ k,C j k+r*d k=0 := by
      rcases (by decide : ∀ v : Fin 2,v=0∨v=1) b with h|h
      · have a0 : swap 0=1 := by rw [show swap 0=omitFamilyIndex b 0 by rfl,h];rfl
        have a1 : swap 1=0 := h
        have eq0 : ∀ k,v (I 1) k+(c 0/c 1)*v (I 0) k=0 := by
          intro k
          have e := eq k
          change finSum (fun i=>c i*v (I i) k)=0 at e
          rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
            AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at e
          change c 0*v (I 0) k+c 1*v (I 1) k=0 at e
          have n : c 1≠0 := by have h:=cp 1;grind only
          have ec := AwgnFieldToolkit.div_mul_cancel (a:=c 0) n
          have ec' := AwgnFieldToolkit.div_mul_cancel (a:=1) n
          have x : (v (I 1) k+(c 0/c 1)*v (I 0) k)*c 1=0 := by grind only
          have y := congrArg (fun q:R=>q*(1/c 1)) x
          grind only
        refine ⟨c 0/c 1,(dual_positive_quantities_nonzero _ _ (cp 0) (cp 1)).2.2.2,fun k=>?_⟩
        rw [←vc,←vd,a0,a1]
        exact eq0 k
      · have a0 : swap 0=0 := by rw [show swap 0=omitFamilyIndex b 0 by rfl,h];rfl
        have a1 : swap 1=1 := h
        refine ⟨c 1/c 0,(dual_positive_quantities_nonzero _ _ (cp 1) (cp 0)).2.2.2,fun k=>?_⟩
        rw [←vc,←vd,a0,a1]
        exact coeff1 k
    obtain ⟨r,rp,re⟩ := route
    have jz : g j=0 := by simpa only [je,weight,Fin.addCases_left] using iz (swap 0)
    refine Or.inr ⟨j,jz,r,rp,re,?_,?_⟩
    · intro k ne
      have jk : Fin.castAdd (f+1) j≠Fin.castAdd (f+1) k := fun h=>ne (Fin.ext (congrArg (fun x : Fin (q+(f+1))=>x.val) h.symm))
      have gk : guard≠Fin.castAdd (f+1) k := by
        intro h
        have e := congrArg Fin.val h
        change q=k.val at e
        have lt := k.isLt
        omega
      have no:=only _ jk gk
      have o := ext _ no (swap 1)
      have f := full rfl _ no
      simpa only [vd,v,weight,Fin.addCases_left] using And.intro o (And.intro f.1 f.2.1)
    · intro k
      let fk := Fin.natAdd q k.succ
      have jf : Fin.castAdd (f+1) j≠fk := by
        intro h
        have e := congrArg Fin.val h
        change j.val=q+k.val+1 at e
        have lt := j.isLt
        omega
      have gf : guard≠fk := by
        intro h
        have e := congrArg Fin.val h
        change q+0=q+(k.val+1) at e
        omega
      have no := only fk jf gf
      have o := ext _ no (swap 1)
      have f := full rfl _ no
      simpa only [vd,v,fk,Fin.addCases_right,Fin.cases_succ] using And.intro o f.2.1

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"

import AWGNFourPlaneCircuitRestrict
import AWGNContainedFullCircuitReindex
import AWGNMixedSecondaryTriangleCoefficients

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

private abbrev planeTri4 (a b c : Fin 4) : Fin 3→Fin 4 :=
  Fin.cases a (Fin.cases b (fun _=>c))

private theorem planeTri4_geometry :
    ∀ a b c : Fin 4,a≠b→a≠c→b≠c→(a=3∨b=3∨c=3)→
    ∃ i j k : Fin 3,i.val<j.val ∧ k≠i ∧ k≠j ∧
      let U := planeTri4 (Fin.castAdd 1 i) (Fin.castAdd 1 j) 3
      (∀ t,∃ u,planeTri4 a b c t=U u) ∧
      (∀ t,planeTri4 a b c t≠Fin.castAdd 1 k) := by decide

set_option maxHeartbeats 21000000 in
theorem three_entry_one_guard_plane_triangle {n f : Nat}
    (M : Fin 3→Fin n→R) (g : Fin n→R) (w : Fin 3→R) (y : Fin f→Fin n→R)
    (I : Fin 3→Fin (3+(1+f))) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ a,0<c a) :
    let V : Fin (3+(1+f))→Fin n→R := Fin.addCases M (Fin.addCases (fun _ : Fin 1=>g) y)
    let wt : Fin (3+(1+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,wt (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∀ j,(∀ i,I i≠j)→0<wt j ∧ V j=(fun _=>0)) →
    ∃ i j k : Fin 3,i.val<j.val ∧ k≠i ∧ k≠j ∧ w i=0 ∧ w j=0 ∧ 0<w k ∧ M k=(fun _=>0) ∧
      (∀ a,y a=(fun _=>0)) ∧
      ∃ r u : R,0<r ∧ 0<u ∧ (∀ a,M i a+r*M j a+u*g a=0) ∧
      CoordinateIndependent (Fin.cases (M j) (fun _ : Fin 1=>g)) := by
  intro V wt iz cz bas ex full
  obtain ⟨J,Ji,zJ,dep,ind,_ort,_fy,jfull,yz,allg⟩ :=
    four_active_plane_circuit_restrict rfl M w (fun _ : Fin 1=>g) y I Ii c iz cz bas ex (fun _=>full)
  let A : Fin 4→Fin n→R := Fin.addCases (motive:=fun _ : Fin (3+1)=>Fin n→R) M (fun _ : Fin 1=>g)
  let W : Fin 4→R := Fin.addCases (motive:=fun _ : Fin (3+1)=>R) w (fun _ : Fin 1=>0)
  change (∀ a,W (J a)=0) at zJ
  change coordinates (fun a=>A (J a)) c=(fun _=>0) at dep
  change (∀ a,CoordinateIndependent (fun b=>A (J (omitFamilyIndex a b)))) at ind
  have jfull := jfull rfl
  change (∀ a,(∀ b,J b≠a)→0<W a ∧ A a=(fun _=>0)) at jfull
  have J3 a : J a=planeTri4 (J 0) (J 1) (J 2) a := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl <;> rfl
  obtain ⟨p,pg⟩ := allg rfl 0
  have hg : J 0=3∨J 1=3∨J 2=3 := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) p with rfl|rfl|rfl
    · exact Or.inl pg
    · exact Or.inr (Or.inl pg)
    · exact Or.inr (Or.inr pg)
  obtain ⟨i,j,k,ij,ki,kj,hT,hOut⟩ := planeTri4_geometry (J 0) (J 1) (J 2)
    (fun e=>(by decide : (0:Fin 3)≠1) (Ji e))
    (fun e=>(by decide : (0:Fin 3)≠2) (Ji e))
    (fun e=>(by decide : (1:Fin 3)≠2) (Ji e)) hg
  let T := planeTri4 (Fin.castAdd 1 i) (Fin.castAdd 1 j) 3
  have incl t : ∃ a,T a=J t := by
    obtain ⟨a,e⟩ := hT t
    exact ⟨a,e.symm.trans (J3 t).symm⟩
  obtain ⟨onto,d,dp,dz,di⟩ := contained_full_circuit_reindex A J T Ji incl c cp dep ind
  have wtA t : W (T t)=0 := by obtain ⟨a,e⟩ := onto t;rw [←e];exact zJ a
  have wi : w i=0 := by
    have h:=wtA 0
    change W (Fin.castAdd 1 i)=0 at h
    simpa only [W,Fin.addCases_left] using h
  have wj : w j=0 := by
    have h:=wtA 1
    change W (Fin.castAdd 1 j)=0 at h
    simpa only [W,Fin.addCases_left] using h
  have hk : 0<w k ∧ M k=(fun _=>0) := by
    have h := jfull (Fin.castAdd 1 k) (fun t=>by rw [J3];exact hOut t)
    simpa only [W,A,Fin.addCases_left] using h
  have a0 : A (T 0)=M i := by change A (Fin.castAdd 1 i)=M i; simp only [A,Fin.addCases_left]
  have a1 : A (T 1)=M j := by change A (Fin.castAdd 1 j)=M j; simp only [A,Fin.addCases_left]
  have a2 : A (T 2)=g := rfl
  obtain ⟨r,u,rp,up,eq⟩ := positive_triangle_coefficients (fun t=>A (T t)) d dp dz
  have e : (fun t : Fin 2=>A (T t.succ))=Fin.cases (M j) (fun _ : Fin 1=>g) :=
    funext (fun t=>Fin.cases (motive:=fun t=>A (T t.succ)=Fin.cases (M j) (fun _ : Fin 1=>g) t)
      a1 (fun t=>by have z : t=0 := Subsingleton.elim _ _;subst t;exact a2) t)
  exact ⟨i,j,k,ij,ki,kj,wi,wj,hk.1,hk.2,yz rfl,r,u,rp,up,
    fun a=>by simpa only [a0,a1,a2] using eq a,e ▸ di⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"

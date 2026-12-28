import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1
import Mathlib
/-!
Take m = 8. The nine shifts of Banks, Freiberg and Maynard (Theorem 1.1)
give a pair of shifts whose difference occurs as a limit of consecutive
prime gaps divided by log p_n. Their statement only needs monotone shifts.

This combines the four proofs in https://lefttosolve.com/r/159421 through
https://lefttosolve.com/r/159424, adapted from @kent234535 and OpenAI.
The sections Distribution and Weights supply the estimates for Grid.
Sampling turns the occupied blocks into a subsequence. The short names
below keep the combined proof within 512 KiB.
-/
open ArithmeticFunction renaming abs_moebius_le_one->b0,add_apply->b1,moebius->b2,mul_apply->b3,mul_zeta_apply->b4,one_apply->b5,vonMangoldt->b6,vonMangoldt_le_log->b7,zeta->b8
open Complex renaming add_re->bA,continuous_ofReal->bB,continuous_re->bE,exp->bG,exp_add->bH,mul_re->bI,neg_re->bJ,norm_exp->bK,norm_natCast->bL,norm_real->bM,ofRealCLM->bN,ofReal_div->bO,ofReal_im->bP,ofReal_mul->bQ,ofReal_natCast->bS,ofReal_one->bV,ofReal_pow->bW,ofReal_re->bX,ofReal_sub->ba,ofReal_sum->bb,re->bc,re_le_norm->bd,real_smul->be
open Filter renaming Tendsto->bf,atTop->bg,eventually_ge_atTop->bh
open Finset renaming Icc->bi,Ico->bj,Ioc->bk,abs_sum_le_sum_abs->bl,card_filter_le->bm,card_le_card->bn,card_univ->bo,disjoint_left->bp,filter_subset->bq,induction_on->br,le_sup->bs,mem_Icc->bu,mem_Ico->bw,mem_Ioc->bx,mem_erase->bz,mem_filter->d0,mem_image->d1,mem_insert->d2,mem_insert_of_mem->d3,mem_insert_self->d4,mem_product->d8,mem_range->dA,mem_sigma->dB,mem_univ->dC,mul_sum->dE,prod_nonneg->dF,range->dI,range_mono->dJ,sum_add_distrib->dP,sum_apply->dR,sum_comm->dT,sum_congr->dU,sum_const->dX,sum_div->dZ,sum_eq_zero->da,sum_erase_add->db,sum_filter->dc,sum_image->dd,sum_le_sum->df,sum_le_sum_of_subset_of_nonneg->dg,sum_mul->dh,sum_mul_sq_le_sq_mul_sq->di,sum_nonneg->dj,sum_sub_distrib->dk,sum_subset->dl,sup_le->dm,univ->dn
open Fintype renaming card->dp
open Function renaming Injective->dq,comp_def->dr
open MeasureTheory renaming Integrable->ds,ae_restrict_mem->dt,integral_congr_ae->du,integral_const_mul->dv,integral_nonneg->dw,setIntegral_congr_fun->dx
open NNReal renaming coe_le_coe->dy,coe_mk->dz,coe_nonneg->e0,mk->e1
open Nat renaming Coprime->e2,add_sub_cancel->e3,add_sub_of_le->e7,card_Icc->eA,cast_mul->eB,cast_nonneg->eC,cast_ofNat->eE,cast_one->eF,cast_pow->eG,cast_zero->eH,div_le_self->eI,div_mul_cancel->eJ,dvd_prime_pow->eK,floor_le->eL,floor_natCast->eM,le_floor_iff->eN,le_of_dvd->eP,lt_floor_add_one->eQ,mem_divisors->eR,pos_of_ne_zero->eS,totient_pos->eT
open Rat renaming cast_inv->eU,cast_natCast->eV,cast_sum->eX
open Real renaming exp->eY,exp_add->eZ,exp_le_exp->ed,exp_log->ee,exp_pos->ef,log_exp->eg,log_le_log->eh,log_le_sub_one_of_pos->ei,log_nonneg->ej,log_pos->ek,log_pow->bQe,norm_eq_abs->en,rpow_add->ep,rpow_def_of_pos->er,rpow_le_rpow_of_nonpos->es,rpow_natCast->et,rpow_neg->eu,rpow_nonneg->ev,rpow_one->ew,rpow_pos_of_pos->ez,rpow_sub->h0,sq_sqrt->h1,sqrt->h3,sqrt_eq_rpow->h4,tendsto_log_atTop->h5
open Set renaming InjOn->h6
open _root_ renaming AddCommMonoid->h7,BorelSpace->h8,Continuous->h9,Equiv->hC,EuclideanSpace->hG,FiniteDimensional->hI,InnerProductSpace->hJ,IsUnit->hN,MeasurableSpace->hO,NeZero->hP,NormedAddCommGroup->hS,NormedSpace->hU,Prod->hV,Set->hW,Summable->hf,WithLp->hg,abs_le->hm,abs_mul->ho,abs_nonneg->j0,abs_of_nonneg->j1,abs_of_nonpos->j2,abs_of_pos->jH,add_le_add->jJ,add_le_add_right->ja,add_nonneg->jb,add_zero->ji,closure_minimal->jj,congrArg->jk,congrFun->jl,contDiff_const->jm,continuous_const->jn,dist_eq_norm->jp,div_eq_mul_inv->jq,div_le_div_iff₀->jr,div_le_div_of_nonneg_right->js,div_le_iff₀->jx,div_le_one->jy,div_le_self->jz,div_lt_iff₀->k0,div_mul_eq_mul_div->k1,div_nonneg->k2,div_pow->kE,harmonic->kI,harmonic_eq_sum_Icc->kK,harmonic_le_one_add_log->kU,if_neg->kX,if_pos->kY,inner->ka,intervalIntegral->kb,inv_pos->kc,isCompact_Icc->ke,ite_true->kf,le_abs_self->kg,le_div_iff₀->kh,le_max_left->ki,le_max_right->kj,le_rfl->kk,le_trans->kl,lt_of_lt_of_le->km,lt_of_not_ge->kn,max->kp,measurableSet_Ioi->kr,mul_assoc->ks,mul_comm->kt,mul_div_assoc->ku,mul_le_mul->kv,mul_le_mul_of_nonneg_left->kw,mul_le_mul_of_nonneg_right->kx,mul_left_comm->ky,mul_nonneg->kz,mul_one->q0,mul_one_div->q1,mul_pos->q2,mul_pow->q3,mul_sub->q4,mul_zero->qD,nhds->qF,norm_add_le->qR,norm_div->qS,norm_mul->qT,norm_neg->qY,norm_nonneg->qa,norm_one->qb,norm_pos_iff->qc,norm_pow->qe,norm_sub_le->qf,norm_sub_rev->qh,norm_sum_le->qi,nsmul_eq_mul->qj,one_div_le_one_div_of_le->qk,one_div_pos->ql,one_le_pow₀->qm,one_mul->qn,one_pow->qp,pow_le_pow_left₀->qq,pow_le_pow_right₀->qr,pow_ne_zero->qs,pow_nonneg->qt,pow_pos->qx,pow_succ->qy,pow_two->u0,riemannZeta->u1,smul_eq_mul->u2,sq_nonneg->u3,sub_add_cancel->u4,sub_eq_add_neg->u5,sub_eq_zero->u8,sub_le_self->uA,sub_ne_zero->uB,sub_nonneg->uC,sub_zero->uD,tendsto_const_nhds->uE,tendsto_natCast_atTop_atTop->uF,tendsto_nat_floor_atTop->uG,tsum_mul_left->uH,tsupport->uI,zero_add->uJ,zero_lt_one->uK,zero_mul->uL
open Fin renaming append->w0,addCases->w1,sum_univ_eq_sum_range->w2,snoc->w3,natAdd->w4,castAdd->w5,cons->w6,append_right->wE,last->wF,append_left->wG,lastCases->wH,snoc_castSucc->wK,snoc_last->wR,prod_univ_castSucc->wU,sum_univ_add->wV,val_castAdd->wZ,prod_univ_add->wa,snoc_injective_iff->wb,cases->wd,sum_univ_castSucc->we,ext->wf,appendEquiv->wg,appendHomeomorph->wh,val_natAdd->wi,insertNthEquiv->wj,zero_succAbove->wk,val_inj->wl,snocEquiv->wm,val->wn,castAdd_inj->wo,natAdd_inj->wp,tail->wq
open DirichletCharacter renaming differentiable_LFunction->wr,LFunctionTrivChar₁->ws,isMultiplicative_toArithmeticFunction->wt,zetaMul_nonneg->wu,LFunction_modOne_eq->wv,card_eq_totient_of_hasEnoughRootsOfUnity->ww,LFunctionTrivChar->wx,LFunction_apply_one_ne_zero->wy,LFunction_ne_zero_of_one_le_re->wz,IsPrimitive->uM,differentiable_LFunctionTrivChar₁->uN,changeLevel_primitiveCharacter->uP,sum_char_inv_mul_char_eq->uQ,LFunction->uR,conductor_changeLevel->uS,LFunction_eq_LSeries->uT,zetaMul->uU,conductor_one->uV
open Metric renaming mem_closedBall->uX,closedBall_subset_closedBall->ua,sphere_subset_closedBall->uc,ball->ud
open Equiv renaming Perm->ue,subtypeEquivRight->uf,ofBijective->ug,sumCongr->uh,symm_apply_apply->ui,refl->uj,piCongrLeft->uk,ofInjective->ul
open Function renaming support->um,Surjective->un,comp_apply->uo,Bijective->uq,uncurry->ur
open Setoid renaming comap->ut,ker->uu,ext->uv
open LSeries renaming abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable->uw,abscissaOfAbsConv->ux,term->uy,term_of_ne_zero->p0
open Nat renaming Prime->p1,mul_le_mul_right->p2,log->p3,nth->p4,succ_mul->p5,le_add_right->p6,infinite_setOfPred_prime->pA,succ_pos->pB,add_le_add_left->pE,prime_nth_prime->pF,add_lt_add_left->pG,floor_le_of_le->pK,nth_strictMono->pM,lt_succ_of_le->pP,zero_lt_one->pR,cast_sum->pS,le_floor->pT,mul_comm->pV,cast_sub->pX,card_Ioo->pY,find_min->pZ,mul_pos->pc,zero_le->pd,find->pe
open Convex renaming norm_image_sub_le_of_norm_deriv_le->pf
open SchwartzMap renaming integrable_pow_mul->pg,compCLMOfContinuousLinearEquiv_apply->ph
open EuclideanSpace renaming equiv->pj,single->pl,inner_single_right->pm,norm_sq_eq->pn
open Subtype renaming ext->po
open Finset renaming prod_mul_distrib->pp,Ioo->pq,mem_Ioo->pr,sum_insert->ps
open Set renaming range->pt,Icc->pv,mem_range->pw,mem_range_self->px,union_subset->py
open WithLp renaming ofLp_sum->pz,toLp->n0
open DifferentiableOn renaming diffContOnCl->n1,analyticOnNhd->n2
open ContDiffBump renaming zero_of_le_dist->n3,nonneg->n4,one_of_mem_closedBall->nA,contDiffAt->nB,le_one->nE
open MeasurableEquiv renaming piFinSuccAbove_symm_apply->nG,coe_sumPiEquivProdPi_symm->nH,coe_piCongrLeft->nK,piFinSuccAbove->nM,piCongrLeft->nN,toLp->nO
open Complex renaming ofReal_zero->nR,cpow_def_of_ne_zero->nX,ofRealCLM_apply->na,norm_of_nonneg->nb,div_ofReal_re->nc,ofReal_add->nd,exp_zero->nf,exp_neg->ng,exp_log->nh,zero_re->ni,one_re->nj,ofReal->nl
open Real renaming dist_eq->nm,log->nn,pi->np,sqrt_le_iff->nq,log_mul->nr
open Module renaming finrank->ns
open Fintype renaming card_fin->nt,sum_equiv->nu,equivFinOfCardEq->nv,sum_prod_type->nw,prod_equiv->nx,equivFin->ny
open NeZero renaming pos->nz,ne->f0
open Quotient renaming inductionOn->f1,mk->f2
open PiLp renaming continuous_apply->f3,norm_apply_le->f4,smul_apply->fA
open Sum renaming inl_ne_inr->fB,inr_ne_inl->fC,inl->fE
open Prod renaming fst->fH,snd->fI
open DirichletCharacter renaming primitiveCharacter->fJ
open Nat renaming totient->fK,factorial->fL,divisors->fM,primeFactors->fN
open Finset renaming Nonempty->fP
open WithLp renaming ofLp->fQ
namespace Distribution
-- Credit: @ddanila
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00d8df809767a9a347deeeb4b90f00b479a04221/proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard.R3.H1.lean
-- Adapted from the nine-block proof by kent234535 (https://lefttosolve.com/r/156198).
-- Banks, Freiberg and Maynard, Theorem 1.1, https://arxiv.org/abs/1404.5094
-- Port: same statement as Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.H1; proof reused from proofs/Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.H1.lean
noncomputable section
open Filter renaming eventually_atTop->zc
open Metric renaming closedBall->zo,sphere->zp
open _root_ renaming Real->C,Complex->Z,Nat-> o,DirichletCharacter-> l,ZMod->Y,Fin->J,ArithmeticFunction->Zb,LSeries->Zk,Finset->Zo,ContDiff->ZE,toArithmeticFunction->ZJ,iteratedDeriv->ZM,Int->ZV,mellinInv->ZX,zero_le_one->QT,AnalyticAt->QV,min->Xk,DifferentiableOn->Xp,gaussSum->Xr,min_le_left->Xz,MulChar->XI,min_le_right->Y5,LSeriesSummable->Yg,div_le_div_of_nonneg_left->YR,mul_le_of_le_one_right->A5,div_pos->Af,mellin->Av,mul_ne_zero->Aw,ContinuousAt->AU,Convex->AV,DifferentiableAt->AW,Units->AZ,dist_zero_right->B1,dvd_mul_left->B2,lt_mem_nhds->Bn,one_le_mul_of_one_le_of_one_le->Br,DiffContOnCl->BN,Measurable->BQ,analyticAt_id->BS,lt_min->Dd,not_lt->Dg,sq_le_sq₀->Dm,sub_self->Dn,AnalyticOnNhd->DG,RCLike->DK,analyticAt_const->DM,closure_ball->DS,convex_closedBall->DW,div_div->DY,dvd_mul_right->DZ,isOpen_Ioi->EG,le_refl->EI,sub_mul->EW,Differentiable->Fw,HasMellin->Fx,LSeries_congr->FA,Monotone->FE,abs_div->FI,abs_of_neg->FJ,add_le_add_left->FK,differentiableAt_id->J0,div_lt_one->J4,iteratedDeriv_succ->JE,le_of_not_ge->JF,lt_of_le_of_ne->JL,map_mul->JM,mul_add->JO,mul_le_mul_iff_right₀->JP,mul_le_of_le_one_left->JQ,neg_div->JT,not_lt_of_ge->JV,zero_sub->Kt,ContinuousOn->UB,IntervalIntegrable->UC,LSeriesSummable_of_bounded_of_one_lt_re->UH,LSeries_one_eq_riemannZeta->UJ,MellinConvergent->UL,abs_sub_comm->UO,contDiffAt_const->Wr,continuousAt_const->Ws,convex_halfSpace_re_ge->Wt,convex_halfSpace_re_gt->Wu,decide_eq_false_iff_not->Ww,decide_eq_true_eq->Wx,differentiableAt_riemannZeta->Wy,div_le_div₀->WB,div_le_one_of_le₀->WC,dslope_of_ne->WE,geom_sum_mul->WX,inner_conj_symm->Gz,inner_smul_right->GA,integrableOn_Ioi_cpow_of_lt->GB,mellinInv_mellin_eq->GO,mul_le_mul_iff_left₀->GU,nhdsWithin_le_nhds->GY,slope_def_field->Tp,summable_geometric_of_lt_one->TD,harmonic_pos->zk
open ArithmeticFunction renaming vonMangoldt_nonneg->YB,LSeriesSummable_mul->AD,LSeries_mul'->Dp,pmul_apply->Dq,vonMangoldt_sum->F2,log->Dr,zeta_apply_ne->KB,intCoe_apply->KC,vonMangoldt_ne_zero_iff->Mo,vonMangoldt_mul_zeta->Mp,pmul_comm->Mq,natCoe_apply->Ms,coe_mul_zeta_apply->Mu,coe_moebius_mul_coe_zeta->Mv
open Complex renaming norm_cpow_eq_rpow_re_of_pos->AF,abs_im_le_norm->YC,mul_im->Ye,sub_re->YH,add_im->J8x,I_re->YK,I_im->YL,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le->Ky,norm_deriv_le_of_forall_mem_sphere_norm_le->Kz,norm_le_abs_re_add_abs_im->KD,cpow_one->Fd,cpow_add->Fe,one_im->Fj,normSq_eq_norm_sq->KE,ext->Fp,ofReal_ofNat->KK,cpow_neg_one->KM,norm_conj->KY,mul_conj->U2,one_re->Ue,sub_im->MA,smul_im->MB,re_add_im->MC,reCLM->MD,pos_iff->Ā,ofReal_neg->Ă,ofReal_cpow->ă,ofReal_add->Ą,norm_intCast->Ć,norm_exp_I_mul_ofReal_sub_one->ć,norm_I->ĉ,nonneg_iff->Ċ,ne_zero_of_re_pos->ċ,mul_cpow_ofReal_nonneg->Č,le_def->č,im->Ď,hasSum_taylorSeries_on_ball->ď,exp_two_pi_mul_I->Đ,exp_nat_mul->đ,exp_int_mul->Ē,exp_conj->ē,differentiableOn_dslope->Ė,cpow_neg->ė,cpow_ne_zero_iff->Ę,continuousAt_ofReal_cpow_const->ę,conj_ofReal->Ě,conj_I->ě,abs_re_le_norm->Ĝ
open Finset renaming insert_Icc_add_one_left_eq_Icc->F3,image_subset_iff->F4,sum_sigma->Fg,mem_of_mem_erase->KH,sum_range_succ->KI,sum_product->KW,sum_sigma'->U0,sum_union->U7,mem_union->U8,sum_bij->Ug,univ_eq_empty->ğ,sum_sq_le_sum_mul_sum_of_sq_le_mul->Ġ,sum_range_sub->ġ,sum_range_by_parts->Ģ,sum_ite_eq'->Ĥ,sum_filter_add_sum_filter_not->ĥ,sum_empty->Ħ,sum_cons->ħ,sum_Ioc_consecutive->ĩ,sum_Ico_consecutive->Ī,cons_induction->ı,card_range->Ĳ,Icc_self->ĵ
open Fintype renaming sum_sigma->KV,sum_of_injective->My,sum_bijective->Mz
open Function renaming update_of_ne->BA
open Int renaming cast_natCast->AN,one_le_abs->Up,cast_zero->Ur,cast_sub->Uv,cast_mul->Uw
open Nat renaming mem_divisorsAntidiagonal->AG,zero_le->Yf,pos_of_dvd_of_pos->Dt,add_le_add_right->Du,card_eq_fintype_card->F5,one_le_iff_ne_zero->F8,le_div_iff_mul_le->Fa,le_ceil->DF,floor_mono->Fl,range_succ_eq_Icc_zero->KG,strong_induction_on->KN,le_succ->Fr,div_pos->Fs,pow_le_pow_left->U3,mul_div_cancel'->U4,div_le_div_left->U5,ceil_lt_add_one->U6,log_mono_right->Uc,cast_ne_zero->Ui,mul_le_mul->Un,succ_pos->Us,sub_lt->Uy,sub_le->Uz
open Real renaming log->W,sqrt->G,rpow_le_rpow_of_exponent_le->Q4,sqrt_nonneg->QB,one_le_rpow->Xn,mul_rpow->XG,sqrt_le_sqrt->YE,rpow_le_rpow->YG,rpow_mul_natCast->AH,pi_pos->BK,sqrt_le_left->Ff,rpow_zero->Fk,sqrt_mul->Fn,rpow_mul->Fo,sqrt_pos->Uk,rpow_two->Ul,sqrt_sq->Uq,summable_nat_rpow->ň,rpow_neg_one->ŉ,rpow_le_one_of_one_le_of_nonpos->Ŋ,pi_gt_three->ŋ,one_rpow->Ō,natLog_le_logb->ō,mul_abs_le_abs_sin->Ŏ,logb->ŏ,log_zero->Ő,log_two_gt_d9->ő,inv_rpow->œ,fourier_iteratedDeriv->Ŕ,fourierInv_eq_fourier_neg->ŕ,fourierChar->Ŗ,div_rpow->Ś
open Set renaming uIcc_of_le->DA,mem_Ioc->Ux,uIcc->UA
open ZMod renaming stdAddChar->X3,isUnit_iff_coprime->A8,stdAddChar_apply->KR,natCast_zmod_val->KS,stdAddChar_coe->KZ,inv_coe_unit->Ub,dft->Fu,val_zero->ķ,val_lt->ĸ,val_injective->Ĺ,unitOfCoprime->ĺ,toCircle->Ļ,natCast_self->ļ,natCast_eq_natCast_iff'->Ľ,finEquiv->ľ,dft_mul_const->Ŀ,dft_dft->ŀ,dft_comp_neg->Ł,dft_apply->ł,coe_unitOfCoprime->Ń,cast_natCast->ń,LSeriesSummable_of_one_lt_re->Ņ
/-! Bombieri–Vinogradov, step H1 of reduction Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.
Proof adapted from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6,
OAI.NumberTheory.PrimeGaps (Apache-2.0; theorem OAI.LargePrimeGaps.bombieriVinogradov via
Siegel–Walfisz). Declarations outside the kernel closure of that theorem were removed. -/
-- OrthantIntegrals
open Filter MeasureTheory
open scoped Topology ContDiff Classical
section
open Set
def XY(k n:o):o:=(b8^k) n
lemma J7(k n:o):XY (k+1) n=∑d∈(fM n),XY k d:=by
 simp only[XY,qy,b4]
lemma HY(f:o->C)(H:∀n,0<=f n)(Q:o):(∑q∈bi 1 Q,(∑d∈(fM q),f d)/(q:C))<=(∑d∈bi 1 Q,f d/(d:C))*(kI Q:C):=by
 let s:=(bi 1 Q).sigma λq=>(fM q);let t:=(bi 1 Q)×ˢ (bi 1 Q);let e:(a:o)×o->o×o:=λx=>(x.2,x.1/x.2)
 have z:∀x∈s,e x∈t:=by
  rintro⟨q,d⟩ r;obtain⟨k,v⟩:=dB.mp r;obtain⟨g,h⟩:=bu.mp k
  obtain⟨u,E⟩:=eR.mp v;have b:0<d:=Dt u g;have c:d<=q:=eP g u;have i:0<q/d:=Fs c b;exact d8.mpr ⟨bu.mpr ⟨b,c.trans h⟩,bu.mpr ⟨i,(eI q d).trans h⟩⟩
 have y:h6 e s:=by
  rintro⟨q,d⟩ r ⟨j,w⟩ F p;obtain⟨k,v⟩:=dB.mp r;obtain⟨B,m⟩:=dB.mp F
  have R:d=w:=jk fH p;have A:q/d=j/w:=jk fI p;have u:d∣q:=(eR.mp v).1;have S:w∣j:=(eR.mp m).1;have V:q=j:=by rw[<-eJ u,<-eJ S,A,R]
  subst w;subst j;rfl
 have X:(∑q∈bi 1 Q,(∑d∈(fM q),f d)/(q:C))=∑x∈s,f (e x).1/(e x).1/(e x).2:=by
  dsimp only[s];rw[Fg];apply dU rfl;intro q k;rw[dZ];apply dU rfl;intro d v;have u:=(eR.mp v).1;dsimp only[e];rw[DY,<-eB,U4 u]
 rw[X]
 calc
  _=∑x∈s.image e,f x.1/(x.1:C)/(x.2:C):=by rw[dd y]
  _<=∑x∈t,f x.1/(x.1:C)/(x.2:C):=dg (F4.mpr z) (λx _ _=>k2 (k2 (H _) (eC _)) (eC _))
  _=_:=by
   simp only[t,KW,jq,dh,dE,kK,eX,eU,eV]
   rw[dT]
lemma Tz(k Q:o):(∑q∈bi 1 Q,(XY k q:C)/(q:C))<=(kI Q:C)^k:=by
 induction k with
 | zero=>
  by_cases y:Q=0
  ·subst Q;simp
  ·let x:1<=Q:=F8.mpr y
   simp[XY,b5,ite_div,x]
 | succ k ih=>
  let h:=HY (λn=>(XY k n:C)) (λn=>eC _) Q
  simp[J7,pS] at ⊢
  apply h.trans;rw[qy];exact kx ih (by simp[kK,eX,eU,eV];exact dj λ_ _=>inv_nonneg.mpr (eC _))
def Kc(f:o->C)(L U q c:o):C:=∑n∈(bk L U).filter (λn=>n % q=c),f n
def XO(f:o->C)(x q c:o):C:=Kc f 0 x q c
end
-- MangoldtBounds
section
open Set
def Q1(x:C)(q:o):NNReal:=(dI q).sup λc=>if e2 c q then
  e1 (|XO b6 ⌊x⌋₊ q c-x/(fK q)|) (j0 _) else 0
lemma WF(X:o){q c:o}(y:c<q)(x:e2 c q):
 |XO b6 X q c-(X:C)/(fK q)|<=(Q1 X q:C):=by
 let h:=bs (f:=λc=>if e2 c q then
  e1 (|XO b6 ⌊(X:C)⌋₊ q c -(X:C)/(fK q)|) (j0 _) else 0) (dA.mpr y)
 let z:=dy.mpr h;simpa[kY x,dz,eM,Q1] using z
def Fv:Prop:=∀A:C,0<A->∃b:C,0<b/\∃M:C,0<M/\∃x₀:C,1<x₀/\∀x:C,x₀<=x->(∑q∈bi 1 ⌊x^(1/2:C)*(W x)^(-b)⌋₊,(Q1 x q:C))<=M*x*(W x)^(-A)
lemma Jj{Q X:o}(x:Q<=X)(z:1<=W (X:C)):(kI Q:C)<=2*W (X:C):=by
 let y:(kI Q:C)<=(kI X:C):=by simp[kI,eX,eU,eV];exact dg (dJ x) (by intros;positivity)
 let u:=kU X;linarith
end
-- CharacterErrors
open Set Asymptotics Complex Real Topology
open scoped Convolution Pointwise ComplexConjugate
def XB(x:C){q:o}(y:l Z q):Z:=∑n∈bk 0 ⌊x⌋₊,y (n:Y q)*(b6 n:Z)
def ZG(x:C){q:o}(y:l Z q):Z:=XB x y-if y=1 then (x:Z) else 0
lemma Wj(x:C){q c:o}(w:0<q) (u:c<q)(z:e2 c q):∑y:l Z q,y (c:Y q)⁻¹*XB x y=((fK q):Z)*(XO b6 ⌊x⌋₊ q c:Z):=by
 have:hP q:=⟨ne_of_gt w⟩;let j:hN (c:Y q):=(A8 c q).mpr z;have v (n:o):(c:Y q)=(n:Y q)↔n%q=c:=by rw[Ľ,Nat.mod_eq_of_lt u];exact eq_comm
 unfold XB;simp_rw[dE,<-ks];rw[dT];simp_rw[<-dh,uQ Z j,v];simp[XO,Kc,bb,dc,dE];apply dU rfl;intro n _
 split_ifs <;> simp
lemma Wi(x:C){q c:o}(y:0<q) (k:c<q)(v:e2 c q):∑w:l Z q,w (c:Y q)⁻¹*ZG x w=((fK q):Z)*((XO b6 ⌊x⌋₊ q c-x/(fK q):C):Z):=by
 have:hP q:=⟨ne_of_gt y⟩;let z:hN (c:Y q):=(A8 c q).mpr v;let j:hN (c:Y q)⁻¹:=by obtain⟨u,z⟩:=z;rw[<-z,Ub];exact(u⁻¹).isUnit
 let t:((fK q):Z)≠0:=mod_cast ne_of_gt (eT.mpr y)
 simp[ZG,q4,dk];rw[Wj x y k v];simp[mul_ite,qD,Ĥ,dC,↓reduceIte,XI.one_apply j,qn];push_cast;field_simp
lemma WG(x:C){q c:o}(z:0<q) (w:c<q)(u:e2 c q):
 |XO b6 ⌊x⌋₊ q c-x/(fK q)|<=(∑y:l Z q,‖ZG x y‖)/((fK q):C):=by
 let v:(0:C)<(fK q):=mod_cast eT.mpr z
 apply(kh v).mpr;let j:=Wi x z w u
 calc
  _=‖((fK q):Z)*((XO b6 ⌊x⌋₊ q c-x/(fK q):C):Z)‖:=by rw[qT,bL,bM,en,kt]
  _=‖∑y:l Z q,y (c:Y q)⁻¹*ZG x y‖:=jk norm j.symm
  _<=∑y:l Z q,‖y (c:Y q)⁻¹*ZG x y‖:=qi _ _
  _<=_:=by apply df;intro y _;rw[qT];exact JQ (qa _) (y.norm_le_one _)
def Ad(x:C)(q:o):C:=(∑y:l Z q,‖ZG x y‖)/((fK q):C)
lemma Wf(x:C)(q:o):0<=Ad x q:=by unfold Ad;positivity
lemma WH(x:C){q:o}(u:0<q):(Q1 x q:C)<=Ad x q:=by
 change(Q1 x q:C)<=(⟨Ad x q,Wf x q⟩:NNReal);apply dy.mpr;apply dm;intro c z
 split_ifs with y
 ·exact dy.mp (WG x u (dA.mp z) y)
 ·exact bot_le
lemma Mb(X:o){q:o}(h:0<q):(∑n∈(bk 0 X).filter (λn=>¬e2 n q),b6 n)<=(p3 2 X:C)*W q:=by
 let S:=(bk 0 X).filter (λn=>¬e2 n q/\b6 n≠0)
 let f:(∑n∈(bk 0 X).filter (λn=>¬e2 n q),b6 n)=∑n∈S,b6 n:=by
  simp[S,dc];apply dU rfl;intro n _;by_cases e:e2 n q <;> by_cases y:b6 n=0 <;> simp[e,y]
 rw[f]
 let u:S⊆(q^(p3 2 X)).divisors:=by
  intro n y;obtain⟨t,v,w⟩:=d0.mp y;obtain⟨p,k,g,_hk,x⟩:=Mo.mp w
  let z:p.Prime:=Nat.prime_iff.mpr g;let r:p∣q:=by by_contra d;let c:=(z.coprime_iff_not_dvd).mpr d;exact v (x ▸ c.pow_left k)
  let j:k<=p3 2 X:=by
   apply Nat.le_log_of_pow_le (by norm_num:1<2)
   calc
    2^k<=p^k:=U3 z.two_le k
    _=n:=x
    _<=X:=(bx.mp t).2
  apply eR.mpr;refine⟨?_,qs _ (ne_of_gt h)⟩;rw[<-x];exact(pow_dvd_pow_of_dvd r k).trans (pow_dvd_pow q j)
 calc
  _<=∑n∈(q^(p3 2 X)).divisors,b6 n:=dg u (λ_ _ _=>YB)
  _=W ((q^(p3 2 X):o):C):=F2
  _=_:=by rw[eG,bQe]
lemma Hv{q:o}(y:0<q)(x:l Z q):(fJ x)=1↔x=1:=by
 have:hP q:=⟨ne_of_gt y⟩;constructor
 ·intro h
  rw[<-uP x,h,l.changeLevel_one]
 ·rintro rfl
  exact l.primitiveCharacter_one
lemma Hi(x:C){q:o}(w:0<q) (y:l Z q):‖XB x y-XB x (fJ y)‖<=(p3 2 ⌊x⌋₊:C)*W q:=by
 have v (n:o) (z:e2 n q):(fJ y) (n:Y y.conductor)=y (n:Y q):=by
  simpa[AN] using y.primitiveCharacter_apply_of_isCoprime z.isCoprime
 have u (n:o) (z:¬e2 n q):y (n:Y q)=0:=y.map_nonunit (λh=>z ((A8 n q).mp h))
 calc
  _=‖∑n∈bk 0 ⌊x⌋₊,(y (n:Y q)-(fJ y) (n:Y y.conductor))*(b6 n:Z)‖:=by
   congr 1;simp[XB,EW,dk]
  _<=∑n∈bk 0 ⌊x⌋₊,‖(y (n:Y q)-(fJ y) (n:Y y.conductor))*(b6 n:Z)‖:=qi _ _
  _<=∑n∈(bk 0 ⌊x⌋₊).filter (λn=>¬e2 n q),b6 n:=by
   rw[dc];apply df;intro n _;by_cases z:e2 n q
   ·simp[z,v n z]
   ·simp[kY z,u n z,Kt,qT,qY,bM,en,j1 YB]
    exact JQ YB ((fJ y).norm_le_one _)
  _<=_:=Mb _ w
lemma Hg(x:C){q:o}(z:0<q) (y:l Z q):‖ZG x y-ZG x (fJ y)‖<=(p3 2 ⌊x⌋₊:C)*W q:=by
 have u:ZG x y-ZG x (fJ y)=XB x y-XB x (fJ y):=by
  simp only[ZG,Hv z y];ring
 rw[u];exact Hi x z y
lemma He(x:C){q:o}(u:0<q) (y:l Z q):‖ZG x y‖<=‖ZG x (fJ y)‖+(p3 2 ⌊x⌋₊:C)*W q:=by
 let z:=qR (ZG x (fJ y)) (ZG x y-ZG x (fJ y))
 rw[add_sub_cancel] at z;exact z.trans (ja (Hg x u y) _)
lemma We(x:C){q:o}(z:0<q):Ad x q<=(∑y:l Z q,‖ZG x (fJ y)‖)/((fK q):C)+(p3 2 ⌊x⌋₊:C)*W q:=by
 have:hP q:=⟨ne_of_gt z⟩;let u:(0:C)<(fK q):=mod_cast eT.mpr z
 let v:dp (l Z q)=(fK q):=by
  simpa[F5] using
   ww Z q
 unfold Ad
 calc
  _<=(∑y:l Z q,(‖ZG x (fJ y)‖+(p3 2 ⌊x⌋₊:C)*W q))/((fK q):C):=js (df (λy _=>He x z y)) u.le
  _=_:=by rw[dP,dX,bo,v,qj,add_div];congr 1;exact mul_div_cancel_left₀ _ u.ne'
def Qc(x:C)(d:o):C:=∑ χ∈(dn:Zo (l Z d)).filter uM,‖ZG x χ‖
lemma K4(x:C)(d:o):0<=Qc x d:=by unfold Qc;positivity
lemma Gv(x:C){q:o}(j:0<q):(∑y:l Z q,‖ZG x (fJ y)‖)<= ∑d∈(fM q),Qc x d:=by
 let i:l Z q->Sigma (l Z):=λy=>⟨y.conductor,(fJ y)⟩
 let lift:Sigma (l Z)->l Z q:=λp=>if h:p.1∣q then l.changeLevel h p.2 else 1
 have u (y:l Z q):lift (i y)=y:=by dsimp[lift,i];rw[dif_pos y.conductor_dvd_level,uP]
 let v:dq i:=by intro y k h;simpa[u] using jk lift h
 let S:=(fM q).sigma (λd=>(dn:Zo (l Z d)).filter uM)
 let z:dn.image i⊆S:=by intro p w;obtain⟨y,_,rfl⟩:=d1.mp w;exact dB.mpr ⟨eR.mpr ⟨y.conductor_dvd_level,ne_of_gt j⟩,d0.mpr ⟨dC _,y.primitiveCharacter_isPrimitive⟩⟩
 calc
  _=∑p∈dn.image i,‖ZG x p.2‖:=by rw[dd (λ_ _ _ _ h=>v h)]
  _<=∑p∈S,‖ZG x p.2‖:=dg z (λ_ _ _=>qa _)
  _=_:=by rw[Fg];rfl
lemma WJ(x:C){q:o}(y:0<q):(Q1 x q:C)<=(∑d∈(fM q),Qc x d)/((fK q):C)+(p3 2 ⌊x⌋₊:C)*W q:=by
 apply(WH x y).trans;apply(We x y).trans;exact FK (js (Gv x y) (eC _)) _
lemma GX(q:o):q<=(fM q).card*(fK q):=by
 calc
  q=∑d∈(fM q),(fK d):=(Nat.sum_totient q).symm
  _<=∑_d∈(fM q),(fK q):=by
   apply df;intro d x
   exact eP (eT.mpr (eS (eR.mp x).2)) (Nat.totient_dvd_of_dvd (eR.mp x).1)
  _=_:=by simp
lemma WD(q:o):XY 2 q=(fM q).card:=by
 rw[show 2=1+1 from rfl,J7]
 calc
  _=∑_d∈(fM q),1:=by
   apply dU rfl;intro d x
   simp[XY,KB (Dt (eR.mp x).1 (eS (eR.mp x).2)).ne']
  _=_:=by simp
lemma Kl(Q:o):(∑q∈bi 1 Q,(1:C)/((fK q):C))<=(kI Q:C)^2:=by
 apply kl (df (g:=λq=>(XY 2 q:C)/(q:C)) ?_) (Tz 2 Q)
 intro q x;let y:(0:C)<q:=mod_cast(bu.mp x).1
 let z:(0:C)<(fK q):=mod_cast eT.mpr (bu.mp x).1
 rw[WD,jr z y,qn];exact_mod_cast GX q
lemma T1(f:o->C)(g:∀n,0<=f n)(Q:o):(∑q∈bi 1 Q,(∑d∈(fM q),f d)/((fK q):C))<=(∑d∈bi 1 Q,f d/((fK d):C))*(kI Q:C)^2:=by
 let s:=(bi 1 Q).sigma λq=>(fM q);let t:=(bi 1 Q)×ˢ (bi 1 Q);let e:(a:o)×o->o×o:=λx=>(x.2,x.1/x.2)
 have z:∀x∈s,e x∈t:=by
  rintro⟨q,d⟩ b;obtain⟨r,w⟩:=dB.mp b;obtain⟨m,i⟩:=bu.mp r
  obtain⟨u,c⟩:=eR.mp w;have v:0<d:=Dt u m;have p:d<=q:=eP m u;have A:0<q/d:=Fs p v;exact d8.mpr ⟨bu.mpr ⟨v,p.trans i⟩,bu.mpr ⟨A,(eI q d).trans i⟩⟩
 have y:h6 e s:=by
  rintro⟨q,d⟩ b ⟨h,j⟩ T S;obtain⟨r,w⟩:=dB.mp b;obtain⟨N,X⟩:=dB.mp T
  have F:d=j:=jk fH S;have E:q/d=h/j:=jk fI S;have u:d∣q:=(eR.mp w).1;have H:j∣h:=(eR.mp X).1;have M:q=h:=by rw[<-eJ u,<-eJ H,E,F]
  subst j;subst h;rfl
 have V:(∑q∈bi 1 Q,(∑d∈(fM q),f d)/((fK q):C))<= ∑x∈s,f (e x).1/(e x).1.totient/(e x).2.totient:=by
  dsimp only[s]
  rw[Fg];apply df;intro q r;rw[dZ];apply df;intro d w;have u:=(eR.mp w).1;have c:0<q:=(bu.mp r).1;have v:0<d:=Dt u c;have B:0<q/d:=Fs (eP c u) v
  have K:((fK d):C)*(q/d).totient<=(fK q):=by have R:=Nat.totient_super_multiplicative d (q/d);rw[U4 u] at R;exact_mod_cast R
  dsimp only[e];rw[DY]
  exact YR (g d) (q2 (by exact_mod_cast eT.mpr v) (by exact_mod_cast eT.mpr B)) K
 apply V.trans
 calc
  _=∑x∈s.image e,f x.1/(x.1.totient:C)/(x.2.totient:C):=by rw[dd y]
  _<=∑x∈t,f x.1/(x.1.totient:C)/(x.2.totient:C):=dg (F4.mpr z) (λx _ _=>k2 (k2 (g _) (eC _)) (eC _))
  _=(∑d∈bi 1 Q,f d/((fK d):C))*(∑k∈bi 1 Q,(1:C)/(fK k)):=by simp only[t,KW,jq,qn,dh,dE];rw[dT]
  _<=_:=kw (Kl Q) (dj (λ_ _=>k2 (g _) (eC _)))
lemma WK(x:C)(Q:o):(∑q∈bi 1 Q,(Q1 x q:C))<=(∑d∈bi 1 Q,Qc x d/((fK d):C))*(kI Q:C)^2+(Q:C)*(p3 2 ⌊x⌋₊:C)*W Q:=by
 calc
  _<=∑q∈bi 1 Q,((∑d∈(fM q),Qc x d)/((fK q):C)+(p3 2 ⌊x⌋₊:C)*W q):=df (λq y=>WJ x (bu.mp y).1)
  _=(∑q∈bi 1 Q,(∑d∈(fM q),Qc x d)/((fK q):C))+ ∑q∈bi 1 Q,(p3 2 ⌊x⌋₊:C)*W q:=dP
  _<=_:=by
   apply jJ (T1 _ (K4 x) Q)
   calc
    _<=∑_q∈bi 1 Q,(p3 2 ⌊x⌋₊:C)*W Q:=by
     apply df;intro q y
     exact kw (eh (mod_cast(bu.mp y).1) (mod_cast(bu.mp y).2)) (eC _)
    _=_:=by simp[ks]
def Zm(T:o)(f:Zb C):Zb C:=⟨λn=>if n<=T then f n else 0,by simp⟩
@[simp] lemma YP (T n:o) (f:Zb C):Zm T f n=if n<=T then f n else 0:=rfl
lemma M2(U V:o):b6 =Zm U b6 +Zm V (b2:Zb C)*Dr -Zm V (b2:Zb C)*Zm U b6*(b8:Zb C)+((b2:Zb C)-Zm V b2)*(b6 -Zm U b6)*(b8:Zb C):=by
 rw[<-Mp];let x:(b2:Zb C)*b8=1:=Mv
 linear_combination (Zm U b6 -b6)*x
def ZY(U:o):Zb C:=(b6 -Zm U b6)*(b8:Zb C)
lemma EZ(U n:o):ZY U n= ∑d∈(fM n),if U<d then b6 d else 0:=by
 rw[ZY,Mu];apply dU rfl;intro d _;change b6 d-(if d<=U then b6 d else 0)=_;by_cases x:d<=U
 ·simp[x,JV x]
 ·simp[x,kn x]
lemma TO(U n:o):0<=ZY U n:=by
 rw[EZ];exact dj (λ_ _=>by split_ifs <;> positivity)
lemma TN(U n:o):ZY U n<=W n:=by
 rw[EZ,<-F2];apply df;intro d _
 split_ifs
 ·rfl
 ·exact YB
lemma TP{U n:o}(z:n<=U):ZY U n=0:=by
 rw[EZ];apply da;intro d x
 let y:=eP (eS (eR.mp x).2) (eR.mp x).1
 exact kX (by omega)
-- AdditiveSieve
lemma TE{x:Type*}(s:Zo x)(a:x->C) (w:x->x->C)(t:∀i∈s,∀j∈s,0<=w i j) (k:∀i∈s,∀j∈s,w i j=w j i):(∑i∈s,∑j∈s,a i*a j*w i j)<=∑i∈s,a i^2*(∑j∈s,w i j):=by
 have v:(∑i∈s,∑j∈s,a i*a j*w i j)<= ∑i∈s,∑j∈s,(a i^2*w i j+a j^2*w i j)/2:=by
  apply df;intro i y;apply df;intro j z;have h:=kz (u3 (a i-a j)) (t i y j z);nlinarith
 have u:(∑i∈s,∑j∈s,a j^2*w i j)=(∑i∈s,∑j∈s,a i^2*w i j):=by rw[dT];apply dU rfl;intro i y;apply dU rfl;intro j z;rw[k j z i y]
 calc
  _<=_:=v
  _=_:=by simp_rw[<-dZ,dP];rw[u];simp only[dE];ring
lemma JU{x E:Type*}[hS E][hJ Z E](s:Zo x)(v:x->E)(c:x->Z):‖∑i∈s,c i • v i‖^2<=∑i∈s,‖c i‖^2*(∑j∈s,‖ka Z (v i) (v j)‖):=by
 calc
  _=∑i∈s,∑j∈s,(conj (c i)*(c j*ka Z (v i) (v j))).re:=by
   rw[hJ.norm_sq_eq_re_inner (𝕜:=Z)];simp only[sum_inner,inner_sum,inner_smul_left,GA,dE,map_sum]
   rw[dT];apply dU rfl;intro i _;apply dU rfl;intro j _;change(c j*(conj (c i)*ka Z (v i) (v j))).re=_;congr 1;ring
  _<=∑i∈s,∑j∈s,‖c i‖*‖c j‖*‖ka Z (v i) (v j)‖:=by
   apply df;intro i _;apply df;intro j _
   simpa only[qT,KY,ks] using
    bd (conj (c i)*(c j*ka Z (v i) (v j)))
  _<=_:=TE s (λi=>‖c i‖) (λi j=>‖ka Z (v i) (v j)‖) (λ_ _ _ _=>qa _) (λi _ j _=>by rw[<-Gz,KY])
lemma WY{z E:Type*}[hS E][hJ Z E](s:Zo z)(v:z->E){B:C}(d:0<=B) (t:∀i∈s,(∑j∈s,‖ka Z (v i) (v j)‖)<=B)(x:E):(∑i∈s,‖ka Z (v i) x‖^2)<=B*‖x‖^2:=by
 let c:z->Z:=λi=>ka Z (v i) x;let y:E:=∑i∈s,c i • v i;let A:C:=∑i∈s,‖c i‖^2;let w:0<=A:=dj (λ_ _=>u3 _)
 let h:‖y‖^2<=B*A:=by
  apply(JU s v c).trans
  calc
   _<=∑i∈s,‖c i‖^2*B:=df (λi f=>kw (t i f) (u3 _))
   _=B*A:=by rw[<-dh,kt]
 let k:ka Z x y=(A:Z):=by simp[y,inner_sum,GA,A,bb];apply dU rfl;intro i _;change ka Z (v i) x*ka Z x (v i)=_;rw[<-Gz x (v i)];simpa[KE,c] using U2 (ka Z (v i) x)
 let g:=norm_inner_le_norm (𝕜:=Z) x y;rw[k,bM,en,j1 w] at g;let e:A^2<=‖x‖^2*‖y‖^2:=by nlinarith[qa x,qa y]
 let r:=kw h (u3 ‖x‖);change A<=B*‖x‖^2;by_cases u:A=0
 ·rw[u]
  exact kz d (u3 _)
 ·apply le_of_mul_le_mul_right (a:=A) ?_ (JL w (Ne.symm u))
  calc
   A*A=A^2:=by ring
   _<=_:=e.trans r
   _=(B*‖x‖^2)*A:=by ring
def Zf(x:C):Z:=bG (Complex.I*(2*np*x:C))
@[simp] lemma ME:Zf 0=1:=by simp[Zf]
@[simp] lemma IB (x:C):‖Zf x‖=1:=by simp[Zf,bK]
lemma FS(x y:C):Zf (x+y)=Zf x*Zf y:=by unfold Zf;rw[<-bH];congr 1;push_cast;ring
lemma FY(x:C):conj (Zf x)=Zf (-x):=by unfold Zf;rw[<-ē];congr 1;simp only[JM,ě,Ě];push_cast;ring
lemma FT(n:o)(x:C):Zf ((n:C)*x)=Zf x^n:=by unfold Zf;rw[<-đ];congr 1;push_cast;ring
lemma Wa{x:C}(w:|x|<=1/2):4*|x|<=‖Zf x-1‖:=by
 rw[Zf,ć];let u:|np*x|<=np/2:=by rw[ho,jH BK];nlinarith[BK]
 let h:=Ŏ u;rw[ho,jH BK] at h;let v:np≠0:=ne_of_gt BK;let z:2/np*(np*|x|)=2*|x|:=by field_simp
 rw[z] at h;let y:2*np*x/2=np*x:=by ring
 rw[y,en,ho,jH (by norm_num:(0:C)<2)];linarith
lemma WR(N:o){x:C}(j:|x|<=1/2)(u:x≠0):‖∑n∈dI N,Zf ((n:C)*x)‖<=1/(2*|x|):=by
 let t:0 < |x|:=abs_pos.mpr u;let y:=Wa j;let e:0<‖Zf x-1‖:=km (by positivity:0<4*|x|) y;let v:=WX (Zf x) N;let z:=jk norm v;rw[qT] at z
 let w:‖Zf x^N-1‖<=2:=by
  calc
   _<=‖Zf x^N‖+‖(1:Z)‖:=qf _ _
   _=2:=by simp[qe];norm_num
 let k:‖∑n∈dI N,Zf x^n‖*(4*|x|)<=2:=by exact(kw y (qa _)).trans (z.trans_le w)
 simp_rw[FT];apply(kh (by positivity:(0:C)<2*|x|)).mpr;nlinarith
lemma HZ{e:Type*}(s:Zo e)(t:e->C)(D:o) (z:∀i∈s,1<=t i/\t i<=D) (b:∀i∈s,∀j∈s,i≠j->1<=|t i-t j|):(∑i∈s,1/t i)<=(kI D:C):=by
 let r:e->o:=λi=>⌊t i⌋₊;let g:∀i∈s,r i∈bi 1 D:=by intro i x;exact bu.mpr ⟨pT (by simpa using(z i x).1),pK (z i x).2⟩
 let y:h6 r s:=by
  intro i x j d c;by_contra u;let h:=b i x j d u;let v:=eL (kl (by norm_num:(0:C)<=1) (z i x).1);let q:=eL (kl (by norm_num:(0:C)<=1) (z j d).1)
  let w:=eQ (t i);let a:=eQ (t j);change ⌊t i⌋₊=⌊t j⌋₊ at c;rw[c] at v w;rcases le_abs.mp h with h|h <;> linarith
 calc
  _<=∑i∈s,1/(r i:C):=by
   apply df;intro i x;apply qk
   ·exact_mod_cast(bu.mp (g i x)).1
   ·exact eL (kl (by norm_num:(0:C)<=1) (z i x).1)
  _=∑k∈s.image r,1/(k:C):=(dd (f:=λk:o=>(1:C)/k) y).symm
  _<=∑k∈bi 1 D,1/(k:C):=dg (F4.mpr g) (λ_ _ _=>by positivity)
  _=_:=by simp[kK]
lemma T0{w:Type*}(s:Zo w)(t:w->C){D:o}(e:0<D)(v:∀i∈s,1/(D:C)<=t i/\t i<=1) (k:∀i∈s,∀j∈s,i≠j->1/(D:C)<=|t i-t j|):(∑i∈s,1/t i)<=(D:C)*(kI D:C):=by
 let x:0<(D:C):=mod_cast e
 let r:=HZ s (λi=>(D:C)*t i) D (λi y=>⟨by let h:=kw (v i y).1 x.le;field_simp at h;nlinarith,by nlinarith[(v i y).2]⟩) (λi y j c z=>by rw[<-q4,ho,jH x];let h:=(jx x).mp (k i y j c z);nlinarith)
 let u:=kw r x.le;rw[dE] at u
 calc
  _=∑i∈s,(D:C)*(1/((D:C)*t i)):=by apply dU rfl;intro i _;field_simp
  _<=_:=u
@[simp] lemma W8 (m:ZV):Zf m=1:=by
 unfold Zf;let he:Complex.I*((2*np*(m:C):C):Z)=(m:Z)*(2*np*Complex.I):=by push_cast;ring
 rw[he,Ē,Đ,one_zpow]
lemma W9(x:C)(m:ZV):Zf (x-m)=Zf x:=by
 rw[u5,FS];let h:Zf (-(m:C))=1:=by simpa using W8 (-m)
 rw[h,q0]
def Yh(x:C):C:=x-(⌊x+1/2⌋:ZV)
lemma FH(x:C):|Yh x|<=1/2:=by let y:=Int.floor_le (x+1/2);let z:=Int.lt_floor_add_one (x+1/2);dsimp[Yh];exact hm.mpr ⟨by linarith,by linarith⟩
lemma W7(x:C):Zf (Yh x)=Zf x:=W9 _ _
lemma WS(N:o)(x:C):(∑n∈dI N,Zf ((n:C)*Yh x))= ∑n∈dI N,Zf ((n:C)*x):=by
 simp_rw[FT,W7]
lemma Wb{z:Type*}(s:Zo z)(x:z->C){D:o} (u:∀i∈s,∀j∈s,i≠j->∀m:ZV,1/(D:C)<=|x i-x j-m|) (a:C){i j:z}(v:i∈s)(w:j∈s)(y:i≠j):1/(D:C)<=|Yh (x i-a)-Yh (x j-a)|:=by
 let h:=u i v j w y (⌊x i-a+1/2⌋-⌊x j-a+1/2⌋);dsimp[Yh];convert h using 2;push_cast;ring
lemma Ja{e:Type*}(s:Zo e)(x:e->C){D:o}(f:0<D) (c:∀i∈s,∀j∈s,i≠j->∀m:ZV,1/(D:C)<=|x i-x j-m|) (N:o){i:e}(g:i∈s):(∑j∈s,‖∑n∈dI N,Zf ((n:C)*(x j-x i))‖)<=(N:C)+(D:C)*(kI D:C):=by
 let t:=s.erase i;let r:=λj=>Yh (x j-x i);have X:0<(D:C):=by exact_mod_cast f
 have a:∀j∈t,1/(D:C)<=|r j|:=by
  intro j y;rcases bz.mp y with ⟨S,R⟩
  exact c j R i g S ⌊x j-x i+1/2⌋
 have F:∀j∈t,r j≠0:=by intro j y Q;have h:=a j y;rw[Q,abs_zero] at h;exact(not_le_of_gt (ql.mpr X)) h
 have p:∀j∈t,∀k∈t,j≠k->1/(D:C)<=|r j-r k|:=by
  intro j y k z u
  exact Wb s x c (x i) (KH y) (KH z) u
 have d:∀b:Bool,(∑j∈t.filter (λj=>decide (0<=r j)=b),1/|r j|)<=(D:C)*(kI D:C):=by
  intro b;apply T0 _ _ f
  ·intro j y
   exact⟨a j ((d0.mp y).1),(FH _).trans (by norm_num)⟩
  ·intro j y k z u
   have h:=p j ((d0.mp y).1) k ((d0.mp z).1) u;have v:=(d0.mp y).2;have w:=(d0.mp z).2;cases b <;> simp only[Ww,Wx,not_le] at v w
   ·simpa only[FJ v,FJ w,neg_sub_neg,UO] using h
   ·simpa only[j1 v,j1 w] using h
 have V:(∑j∈t,1/|r j|)<=2*(D:C)*(kI D:C):=by have B:=d true;have H:=d false;simp only[Wx,Ww] at B H;have E:=ĥ t (λj=>0<=r j) (λj=>1/|r j|);linarith
 have q:(∑j∈t,‖∑n∈dI N,Zf ((n:C)*(x j-x i))‖)<=(D:C)*(kI D:C):=by
  calc
   _<=∑j∈t,1/(2*|r j|):=by apply df;intro j y;rw[<-WS];exact WR N (FH _) (F j y)
   _=(∑j∈t,1/|r j|)/2:=by rw[dZ];apply dU rfl;intro j _;ring
   _<=_:=by linarith
 rw[<-db _ _ g];have A:‖∑n∈dI N,Zf ((n:C)*(x i-x i))‖=(N:C):=by simp
 rw[A];linarith
def Yi(N:o)(x:C):hG Z (J N):=n0 2 (λn=>Zf (-((n:o):C)*x))
lemma Gw(N:o)(y x:C):ka Z (Yi N y) (Yi N x)= ∑n∈dI N,Zf ((n:C)*(y-x)):=by
 simp only[PiLp.inner_apply,DK.inner_apply,Yi]
 simp_rw[kt (Zf _)];simp_rw[FY,<-FS];have z:∀n:J N,-(-((n:o):C)*y)+(-((n:o):C)*x)=((n:o):C)*(y-x):=by intro n;ring
 simp_rw[z];exact w2 (λn:o=>Zf ((n:C)*(y-x))) N
lemma Gx(N:o)(x:C)(a:J N->Z):ka Z (Yi N x) (n0 2 a)= ∑n:J N,a n*Zf (((n:o):C)*x):=by
 simp[PiLp.inner_apply,DK.inner_apply,Yi];apply dU rfl;intro n _;rw[FY];congr 2;ring
lemma UP{y:Type*}(s:Zo y)(x:y->C){D:o}(w:0<D) (u:∀i∈s,∀j∈s,i≠j->∀m:ZV,1/(D:C)<=|x i-x j-m|) (N:o)(a:J N->Z):(∑i∈s,‖∑n:J N,a n*Zf (((n:o):C)*x i)‖^2)<=((N:C)+(D:C)*(kI D:C))*(∑n:J N,‖a n‖^2):=by
 have g:0<=(kI D:C):=by rw[kK,eX];exact dj (λ_ _=>by simp only[eU,eV];positivity)
 have v:0<=(N:C)+(D:C)*(kI D:C):=by positivity
 have f:∀i∈s,(∑j∈s,‖ka Z (Yi N (x i))
  (Yi N (x j))‖)<=(N:C)+(D:C)*(kI D:C):=by
  intro i r;simp_rw[Gw]
  have e:=Ja s (λi=>-x i) w (λj c k d z m=>by
    have h:=u j c k d z (-m);have t:-x j- -x k-(m:C)=-(x j-x k-(-m:ZV)):=by push_cast;ring
    rw[t,abs_neg];exact h) N r
  convert e using 1;apply dU rfl;intro j _;congr 1;apply dU rfl;intro n _;congr 1;ring
 have h:=WY s (λi=>Yi N (x i)) v f (n0 2 a);simpa only[Gx,pn,hg.ofLp_toLp] using h
lemma HV(r:ℚ)(z:r≠0):1/(r.den:C)<=|(r:C)|:=by
 let y:r.num≠0:=λh=>z (Rat.zero_of_num_zero h);let x:(1:C)<=|(r.num:C)|:=mod_cast Up y
 rw[Rat.cast_def,FI,jH (mod_cast r.den_pos:(0:C)<r.den)];exact js x (eC _)
lemma HX{r t:ℚ}{Q:o} (z:0<=r/\r<1)(u:0<=t/\t<1)(j:r≠t) (c:r.den<=Q)(k:t.den<=Q)(m:ZV):1/((Q^2:o):C)<=|(r:C)-(t:C)-m|:=by
 let e:r-t-(m:ℚ)≠0:=by
  intro x
  let w:m=0:=by
   let d:(-1:ℚ)<(m:ℚ):=by linarith[z.1,u.2]
   let v:(m:ℚ)<1:=by linarith[u.1,z.2]
   let g:(-1:ZV)< m:=mod_cast d
   let h:m<1:=mod_cast v
   omega
  simp[w,Ur,uD,u8] at x;exact j x
 let f:(r-t-(m:ℚ)).den<=Q^2:=by
  rw[Rat.sub_intCast_den]
  calc
   _<=r.den*t.den:=eP (pc r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
   _<=Q*Q:=Un c k
   _=_:=by ring
 let y:=HV (r-t-(m:ℚ)) e;push_cast at y
 exact(qk (mod_cast(r-t-(m:ℚ)).den_pos:(0:C)<(r-t-(m:ℚ)).den) (mod_cast f)).trans y
lemma HW(s:Zo ℚ){Q:o}(v:0<Q) (x:∀r∈s,0<=r/\r<1/\r.den<=Q)(N:o)(a:J N->Z):(∑r∈s,‖∑n:J N,a n*Zf (((n:o):C)*(r:C))‖^2)<=((N:C)+(Q:C)^2*(kI (Q^2):C))*(∑n:J N,‖a n‖^2):=by
 let h:=UP s (λr=>(r:C)) (qx v 2) (λr y t z u m=>HX
   ⟨(x r y).1,(x r y).2.1⟩ ⟨(x t z).1,(x t z).2.1⟩ u
   (x r y).2.2 (x t z).2.2 m) N a
 simpa[eG] using h
-- MultiplicativeSieve
lemma Wq{q:o}[hP q](a:Y q):conj (X3 a)=X3 (-a):=by
 rw[KR,KR,AddChar.map_neg_eq_inv];exact Circle.coe_inv_eq_conj (Ļ a) |>.symm
lemma Wp{q:o}[hP q](x:l Z q):conj (Xr x X3)=Fu (x⁻¹:l Z q) 1:=by
 simp[Xr,map_sum,JM,ł,u2,q0];apply dU rfl;intro a _;rw[Wq];let h:conj (x a)=(x⁻¹) a:=XI.star_apply' x a;rw[h,kt]
lemma Hz{q:o}[hP q]{x:l Z q} (z:(uM x)):Xr x X3*conj (Xr x X3)=(q:Z):=by
 let u:Fu x=(λk=>x⁻¹ (-k)*Xr x X3):=by funext k;exact z.fourierTransform_eq_inv_mul_gaussSum k
 let y:=jl (ŀ x) (-1);rw[u,Ŀ,Ł] at y;change Fu (x⁻¹:l Z q) (-(-1))*Xr x X3=_ at y;simp[neg_neg,map_one,u2,q0] at y;rw[Wp,kt];exact y
lemma K6{q:o}[hP q]{y:l Z q}(x:(uM y)):‖Xr y X3‖^2=(q:C):=by
 let h:=Hz x;rw[U2,KE] at h;exact_mod_cast h
def YQ{q:o}[hP q](u:(Y q)ˣ):hG Z (l Z q):=n0 2 (λx=>x u)
lemma Wo{q:o}[hP q](x:l Z q)(u:(Y q)ˣ):conj (x u)=x (u.val⁻¹):=by
 change star (x (u:Y q))=_;rw[XI.star_apply',XI.inv_apply,Ring.inverse_unit,Ub]
lemma Gy{q:o}[hP q](u v:(Y q)ˣ):ka Z (YQ u) (YQ v)=if u=v then ((fK q):Z) else 0:=by
 simp[PiLp.inner_apply,DK.inner_apply,YQ];simp_rw[Wo]
 let y:(∑x:l Z q,x v*x (u.val⁻¹))= ∑x:l Z q,x (u.val⁻¹)*x v:=by
  apply dU rfl;intro x _;rw[kt]
 rw[y,uQ Z u.isUnit];simp[AZ.val_inj]
lemma Wk{q:o}[hP q](f:(Y q)ˣ->Z):(∑y:l Z q,‖∑u:(Y q)ˣ,f u*y u‖^2)<=((fK q):C)*(∑u:(Y q)ˣ,‖f u‖^2):=by
 let x:∀u:(Y q)ˣ,(∑v:(Y q)ˣ,‖ka Z (YQ u) (YQ v)‖)=((fK q):C):=by
  intro u;simp[Gy];simp_rw[apply_ite norm];simp
 let h:=JU dn (λu:(Y q)ˣ=>YQ u) f
 simp_rw[x] at h;rw[<-dh,kt] at h;rw[pn] at h;simpa[pz,hg.ofLp_smul,YQ,dR,Pi.smul_apply,u2] using h
def Qh{q N:o}(a:J N->Z)(x:l Z q):Z:=∑n:J N,a n*x ((n:o):Y q)
def QJ{q N:o}[hP q](a:J N->Z)(u:Y q):Z:=∑n:J N,a n*X3 (((n:o):Y q)*u)
lemma EP{q:o}{y:l Z q}(x:(uM y)):(y⁻¹).IsPrimitive:=by
 change(y⁻¹).conductor=q;rw[l.conductor_inv];exact x
lemma GW{q:o}[hP q](y:l Z q)(f:Y q->Z):(∑x:Y q,y x*f x)=∑u:(Y q)ˣ,y u*f u:=by
 symm;apply My AZ.val AZ.val_injective
 ·intro x v
  let z:¬hN x:=by rintro⟨u,rfl⟩;exact v ⟨u,rfl⟩
  rw[XI.map_nonunit _ z,uL]
 ·intro u
  rfl
lemma K5{q N:o}[hP q](a:J N->Z){y:l Z q}(z:(uM y)):Xr (y⁻¹) X3*Qh a y= ∑u:(Y q)ˣ,QJ (q:=q) a (u:Y q)*(y⁻¹) u:=by
 have v (n:J N):=gaussSum_mulShift_of_isPrimitive X3 (EP z) (((n:o):Y q))
 simp[inv_inv] at v;unfold Qh;rw[dE]
 calc
  _=∑n:J N,a n*Xr (y⁻¹) (X3.mulShift (((n:o):Y q))):=by apply dU rfl;intro n _;rw[v];ring
  _=∑x:Y q,(y⁻¹) x*QJ a x:=by simp[Xr,AddChar.mulShift_apply,dE,QJ];rw[dT];apply dU rfl;intro x _;apply dU rfl;intro n _;ring
  _=∑u:(Y q)ˣ,(y⁻¹) u*QJ (q:=q) a (u:Y q):=GW _ _
  _=_:=by apply dU rfl;intro u _;rw[kt]
lemma Hy{q N:o}[hP q](a:J N->Z):(q:C)/((fK q):C)*(∑x∈(dn:Zo (l Z q)).filter (λx=>(uM x)),‖Qh a x‖^2)<= ∑u:(Y q)ˣ,‖QJ (q:=q) a (u:Y q)‖^2:=by
 let y:(0:C)<(fK q):=mod_cast eT.mpr (nz q)
 let j:(q:C)*(∑x∈(dn:Zo (l Z q)).filter (λx=>(uM x)),‖Qh a x‖^2)<=((fK q):C)*(∑u:(Y q)ˣ,‖QJ (q:=q) a (u:Y q)‖^2):=by
  rw[dE]
  calc
   _=∑x∈(dn:Zo (l Z q)).filter (λx=>(uM x)),‖∑u:(Y q)ˣ,QJ (q:=q) a (u:Y q)*(x⁻¹) u‖^2:=by
    apply dU rfl;intro x v;let w:=(d0.mp v).2;let h:=jk (λz:Z=>‖z‖^2) (K5 a w)
    rwa [qT,q3,K6 (EP w)] at h
   _<=∑x:l Z q,‖∑u:(Y q)ˣ,QJ (q:=q) a (u:Y q)*(x⁻¹) u‖^2:=dg (bq _ _) (λ_ _ _=>u3 _)
   _=∑x:l Z q,‖∑u:(Y q)ˣ,QJ (q:=q) a (u:Y q)*x u‖^2:=by
    exact Mz (λx:l Z q=>x⁻¹)
     inv_involutive.bijective _ _ (λ_=>rfl)
   _<=_:=Wk _
 rw[k1];exact(jx y).mpr (by simpa[kt] using j)
def YA{q:o}[hP q](u:(Y q)ˣ):ℚ:=(u.val.val:ℚ)/q
lemma Kp{q:o}[hP q](u:(Y q)ˣ):(YA u).den=q:=by
 have x:e2 u.val.val q:=(A8 _ _).mp (by simpa only[KS] using u.isUnit)
 have y:YA u=Rat.divInt (u.val.val:ZV) (q:ZV):=by rw[Rat.divInt_eq_div];simp only[YA,AN]
 rw[y,Rat.den_divInt];simp only[kX (Int.natCast_ne_zero.mpr (f0 q)),Int.natAbs_natCast,Int.gcd_natCast_natCast,x.symm.gcd_eq_one,Nat.div_one]
lemma Ko{q:o}[hP q](u:(Y q)ˣ):0<=YA u/\YA u<1:=by
 let x:(0:ℚ)<q:=mod_cast nz q
 exact⟨k2 (eC _) x.le,(J4 x).mpr (mod_cast ĸ u.val)⟩
def BV{Q:o}(x:Σ q:J Q,(Y (q.val+1))ˣ):ℚ:=YA x.2
lemma WT(Q:o):dq (BV (Q:=Q)):=by
 rintro⟨q,u⟩ ⟨r,v⟩ y;have w:=jk Rat.den y;simp only[BV,Kp] at w;have k:q=r:=wf (by omega);subst r
 have t:u=v:=by
  apply AZ.val_injective;apply Ĺ;change(u.val.val:ℚ)/(q.val+1:o)=(v.val.val:ℚ)/(q.val+1:o) at y;have j:((q.val+1:o):ℚ)≠0:=by positivity
  have z:=(div_left_inj' j).mp y;exact_mod_cast z
 subst v;rfl
lemma GQ{q N:o}[hP q](a:J N->Z)(u:(Y q)ˣ):QJ (q:=q) a (u:Y q)= ∑n:J N,a n*Zf (((n:o):C)*(YA u:C)):=by
 unfold QJ;apply dU rfl;intro n _;congr 1;have y:(((n:o)*u.val.val:o):Y q)=((n:o):Y q)*(u:Y q):=by simp
 rw[<-y];have x:=KZ (N:=q) (((n:o)*u.val.val:o):ZV);simp only[AN] at x;rw[x];unfold Zf YA;push_cast;congr 1;ring
lemma EL(Q N:o)(a:J N->Z):(∑q:J Q,((q.val+1:o):C)/((q.val+1).totient:C)*(∑x∈(dn:Zo (l Z (q.val+1))).filter (λx=>(uM x)),‖Qh a x‖^2))<=((N:C)+(Q:C)^2*(kI (Q^2):C))*(∑n:J N,‖a n‖^2):=by
 by_cases z:Q=0
 ·subst Q
  simp[ğ,Ħ,eH,zero_pow (by decide:2≠0),uL,ji]
  positivity
 let y:0<Q:=eS z;let s:Zo ℚ:=dn.image (BV (Q:=Q))
 let w:∀r∈s,0<=r/\r<1/\r.den<=Q:=by
  intro r v;obtain⟨⟨q,u⟩,_,rfl⟩:=d1.mp v
  exact⟨(Ko u).1,(Ko u).2,by
   rw[BV,Kp];omega⟩
 calc
  _<=∑q:J Q,∑u:(Y (q.val+1))ˣ,‖QJ (q:=q.val+1) a (u:Y (q.val+1))‖^2:=df (λ_ _=>Hy a)
  _=∑r∈s,‖∑n:J N,a n*Zf (((n:o):C)*(r:C))‖^2:=by dsimp[s];rw[dd (WT Q).injOn,KV];apply dU rfl;intro q _;apply dU rfl;intro u _;rw[GQ];rfl
  _<=_:=HW s y w N a
lemma Mg{z:Type*}(s:Zo z)(w f g:z->C) (y:∀i∈s,0<=w i):(∑i∈s,w i*(f i*g i))^2<=(∑i∈s,w i*f i^2)*(∑i∈s,w i*g i^2):=by
 apply Ġ
 ·intro i x
  exact kz (y i x) (u3 _)
 ·intro i x
  exact kz (y i x) (u3 _)
 ·intro i _
  exact le_of_eq (by ring)
def ZN(Q:o) (f:(q:J Q)->l Z (q.val+1)->C):C:=∑q:J Q,((q.val+1:o):C)/((q.val+1).totient:C)* ∑x∈(dn:Zo (l Z (q.val+1))).filter (λx=>(uM x)),f q x
lemma EO{Q:o} (f:(q:J Q)->l Z (q.val+1)->C)(y:∀q x,0<=f q x):0<=ZN Q f:=by
 apply dj;intro q _;exact kz (by positivity) (dj (λx _=>y q x))
lemma Hr{Q:o} (f g:(q:J Q)->l Z (q.val+1)->C):(ZN Q (λq y=>f q y*g q y))^2<=ZN Q (λq y=>f q y^2)*ZN Q (λq y=>g q y^2):=by
 let w:(Σ q:J Q,l Z (q.val+1))->C:=λx=>if x.2.IsPrimitive then ((x.1.val+1:o):C)/((x.1.val+1).totient:C) else 0
 have u (x:Σ q:J Q,l Z (q.val+1)):0<=w x:=by dsimp[w];split <;> positivity
 have z (a:(q:J Q)->l Z (q.val+1)->C):(∑x:Σ q:J Q,l Z (q.val+1),w x*a x.1 x.2)=ZN Q a:=by
  rw[KV];unfold ZN;apply dU rfl;intro q _;rw[dE,dc];apply dU rfl;intro y _;dsimp[w];split <;> simp_all
 let h:=Mg dn w (λx=>f x.1 x.2) (λx=>g x.1 x.2) (λx _=>u x)
 rw[<-z (λq y=>f q y*g q y),<-z (λq y=>f q y^2),<-z (λq y=>g q y^2)]
 exact h
lemma W0(Q M N:o)(a:J M->Z)(b:J N->Z):(ZN Q (λ_ x=>‖Qh a x*Qh b x‖))^2<=(((M:C)+(Q:C)^2*(kI (Q^2):C))*(∑m:J M,‖a m‖^2))*(((N:C)+(Q:C)^2*(kI (Q^2):C))*(∑n:J N,‖b n‖^2)):=by
 let h:=Hr (Q:=Q) (λ_ x=>‖Qh a x‖) (λ_ x=>‖Qh b x‖)
 simp[qT]
 exact h.trans (kv (EL Q M a) (EL Q N b) (EO _ (λ_ _=>u3 _)) ((EO _ (λ_ _=>u3 _)).trans (EL Q M a)))
lemma WQ{y:Type*}[DecidableEq y](s:Zo y)(x:y->C){D:o}(v:0<D) (u:∀i∈s,∀j∈s,i≠j->∀m:ZV,1/(D:C)<=|x i-x j-m|) (N:o){i:y}(z:i∈s):(∑j∈s.erase i,‖∑n∈dI N,Zf ((n:C)*(x j-x i))‖)<=(D:C)*(kI D:C):=by
 let h:=Ja s x v u N z;rw[<-db _ _ z] at h;let w:‖∑n∈dI N,Zf ((n:C)*(x i-x i))‖=(N:C):=by simp
 rw[w] at h;linarith
lemma T7{q:o}[hP q]{a b:Y q} (z:a≠b)(m:ZV):1/(q:C)<=|(a.val:C)/q-(b.val:C)/q-m|:=by
 have v:(a.val:ZV)-(b.val:ZV)-m*(q:ZV)≠0:=by
  intro x;have h:=jk (λt:ZV=>(t:Y q)) x;simp only[Uv,AN,Uw,ļ,qD,uD,Ur,KS] at h
  exact z (u8.mp h)
 have u:(1:C)<=|(((a.val:ZV)-(b.val:ZV)-m*(q:ZV)):C)|:=by exact_mod_cast Up v
 have y:(0:C)<q:=by exact_mod_cast nz q
 have x:(a.val:C)/q-(b.val:C)/q-m=((((a.val:ZV)-(b.val:ZV)-m*(q:ZV)):ZV):C)/(q:C):=by
  push_cast;field_simp
 rw[x,FI,jH y]
 simpa only[Uv,Uw,AN] using
  js u y.le
lemma GR{q N:o}[hP q](u:Y q):QJ (q:=q) (λ_:J N=>1) u= ∑n∈dI N,Zf ((n:C)*((u.val:C)/q)):=by
 unfold QJ;rw[<-w2];apply dU rfl;intro n _;rw[qn];have y:(((n:o)*u.val:o):Y q)=((n:o):Y q)*u:=by simp
 rw[<-y];have x:=KZ (N:=q) (((n:o)*u.val:o):ZV);simp only[AN] at x;rw[x];unfold Zf;push_cast;congr 1;ring
lemma K7{q:o}(d:1<q){y:l Z q} (z:(uM y))(N:o):‖∑n:J N,y ((n:o):Y q)‖<=G q*(kI q:C):=by
 let:hP q:=⟨by omega⟩;let:Fact (1<q):=⟨d⟩;let w:Y q->C:=λx=>(x.val:C)/q;let f:Y q->C:=λu=>‖∑n∈dI N,Zf ((n:C)*w u)‖
 let g:(∑u∈(dn:Zo (Y q)).erase 0,f u)<=(q:C)*(kI q:C):=by
  let h:=WQ dn w (by omega:0<q) (λ_ _ _ _ j m=>T7 j m) N (dC (0:Y q))
  simpa[w,ķ,eH,zero_div,uD,f] using h
 let s:dn.image (λu:(Y q)ˣ=>(u:Y q))⊆(dn:Zo (Y q)).erase 0:=by intro x a;obtain⟨u,_,rfl⟩:=d1.mp a;exact bz.mpr ⟨AZ.ne_zero u,dC _⟩
 let c:=K5 (λ_:J N=>1) z
 let v:‖Xr (y⁻¹) X3‖*‖∑n:J N,y ((n:o):Y q)‖<=(q:C)*(kI q:C):=by
  calc
   _=‖∑u:(Y q)ˣ,QJ (q:=q) (λ_:J N=>1) (u:Y q)*(y⁻¹) u‖:=by simpa[qT,Qh,qn] using jk norm c
   _<=∑u:(Y q)ˣ,‖QJ (q:=q) (λ_:J N=>1) (u:Y q)*(y⁻¹) u‖:=qi _ _
   _<=∑u:(Y q)ˣ,f (u:Y q):=by apply df;intro u _;rw[qT,GR];exact A5 (qa _) ((y⁻¹).norm_le_one _)
   _=∑x∈dn.image (λu:(Y q)ˣ=>(u:Y q)),f x:=by rw[dd AZ.val_injective.injOn]
   _<=∑x∈(dn:Zo (Y q)).erase 0,f x:=dg s (λ_ _ _=>qa _)
   _<=_:=g
 let e:‖Xr (y⁻¹) X3‖=G q:=by let b:=K6 (EP z);rw[<-b,Uq (qa _)]
 rw[e] at v;let k:(G (q:C))^2=(q:C):=h1 (eC _);let t:0<G (q:C):=Uk.mpr (mod_cast(show 0<q by omega))
 let r:(q:C)*(kI q:C)=G q*(G q*(kI q:C)):=by
  calc
   _=(G (q:C))^2*(kI q:C):=by rw[k]
   _=_:=by ring
 rw[r] at v;exact(JP t).mp v
-- VaughanIdentity
lemma GT(g:o->Z)(w:o->C)(v:FE w) (k:0<=w 0){B:C}(e:0<=B)(N:o) (u:∀n≤N,‖∑i∈dI n,g i‖<=B):‖∑i∈dI N,(w i:Z)*g i‖<=2*w (N-1)*B:=by
 have x (n:o):0<=w n:=k.trans (v (Yf n));have y (n:o):0<=w (n+1)-w n:=uC.mpr (v (by omega));have z:=Ģ w g N;simp only[be] at z;rw[z]
 calc
  _<=‖(w (N-1):Z)*(∑i∈dI N,g i)‖+ ‖∑i∈dI (N-1),((w (i+1)-w i:C):Z)*(∑j∈dI (i+1),g j)‖:=qf _ _
  _<=w (N-1)*B+(∑i∈dI (N-1),(w (i+1)-w i)*B):=by
   apply jJ
   ·rw[qT,bM,en,j1 (x _)]
    exact kw (u N kk) (x _)
   ·refine(qi _ _).trans (df ?_)
    intro i t;rw[qT,bM,en,j1 (y _)];exact kw (u (i+1) (by have h:=dA.mp t;omega)) (y _)
  _=w (N-1)*B+(w (N-1)-w 0)*B:=by rw[<-dh,ġ]
  _<=_:=by nlinarith
lemma Qq:FE (λn:o=>W n):=by
 intro n m y;by_cases z:n=0
 ·subst n
  simp[eH,Ő];by_cases x:m=0
  ·simp[x]
  ·exact ej (mod_cast F8.mpr x)
 ·exact eh (mod_cast eS z) (mod_cast y)
lemma HB{q:o}(v:1<q){x:l Z q} (y:(uM x))(N:o):‖∑n∈dI N,(W n:Z)*x (n:Y q)‖<=2*W N*(G q*(kI q:C)):=by
 let u:0<=(kI q:C):=mod_cast(zk (by omega:q≠0)).le
 let z:0<=G q*(kI q:C):=kz (QB _) u
 let h:=GT (λn=>x (n:Y q)) (λn:o=>W n)
  Qq (by simp) z N (λn _=>by rw[<-w2 (λi:o=>x (i:Y q)) n];exact K7 v y n)
 exact h.trans (kx (kw (Qq (Uz N 1)) (by norm_num)) z)
lemma HE{q:o}(z:1<q){x:l Z q} (y:(uM x))(X D:o)(a:o->Z):‖∑d∈bi 1 D,a d*x (d:Y q)*(∑n∈dI (X/d+1),(W n:Z)*x (n:Y q))‖<=(∑d∈bi 1 D,‖a d‖)*(2*W (X+1:o)*(G q*(kI q:C))):=by
 calc
  _<=∑d∈bi 1 D,‖a d*x (d:Y q)*(∑n∈dI (X/d+1),(W n:Z)*x (n:Y q))‖:=qi _ _
  _<=∑d∈bi 1 D,‖a d‖*(2*W (X+1:o)*(G q*(kI q:C))):=by
   apply df;intro d _;rw[qT,qT];apply kv
   ·exact A5 (qa _) (x.norm_le_one _)
   ·exact(HB z y _).trans
     (kx (kw (Qq (Du (eI X d) 1)) (by norm_num)) (kz (QB _) (mod_cast(zk (by omega:q≠0)).le)))
   ·exact qa _
   ·exact qa _
  _=_:=by rw[dh]
lemma HD{q:o}(z:1<q){x:l Z q} (y:(uM x))(X D:o)(a:o->Z):‖∑d∈bi 1 D,a d*x (d:Y q)*(∑n∈dI (X/d+1),x (n:Y q))‖<=(∑d∈bi 1 D,‖a d‖)*(G q*(kI q:C)):=by
 calc
  _<=∑d∈bi 1 D,‖a d*x (d:Y q)*(∑n∈dI (X/d+1),x (n:Y q))‖:=qi _ _
  _<=∑d∈bi 1 D,‖a d‖*(G q*(kI q:C)):=by
   apply df;intro d _;rw[qT,qT];apply kv
   ·exact A5 (qa _) (x.norm_le_one _)
   ·rw[<-w2 (λi:o=>x (i:Y q)) (X/d+1)]
    exact K7 z y (X/d+1)
   ·exact qa _
   ·exact qa _
  _=_:=by rw[dh]
def Zq{N:o}(a:J N->Z):C:=G (∑n:J N,‖a n‖^2)
lemma Xd{N:o}(a:J N->Z):0<=Zq a:=QB _
lemma AB{N:o}(a:J N->Z):Zq a^2=∑n:J N,‖a n‖^2:=h1 (dj (λ_ _=>u3 _))
def Zw{N:o}(p:J N->Prop)(a:J N->Z):J N->Z:=λn=>if p n then a n else 0
lemma Bv{N:o}(p:J N->Prop)(a:J N->Z):Zq (Zw p a)<=Zq a:=by
 apply YE;apply df;intro n _;dsimp[Zw];split <;> simp
lemma Kf{N:o}(p:J N->Prop)(a:J N->Z):Zq (Zw p a)^2+Zq (Zw (λn=>¬p n) a)^2=Zq a^2:=by
 rw[AB,AB,AB,<-dP];apply dU rfl;intro n _;by_cases h:p n <;> simp[Zw,h]
lemma Th{M N:o}(p:J M->Prop)(r:J N->Prop) (a:J M->Z)(b:J N->Z):Zq (Zw p a)*Zq (Zw r b)+Zq (Zw (λm=>¬p m) a)*Zq (Zw (λn=>¬r n) b)<=Zq a*Zq b:=by
 let h:=di (dn:Zo Bool) (λz=>if z then Zq (Zw p a) else Zq (Zw (λm=>¬p m) a)) (λz=>if z then Zq (Zw r b) else Zq (Zw (λn=>¬r n) b))
 simp at h;rw[Kf,Kf,<-q3] at h
 exact(Dm (jb (kz (Xd _) (Xd _)) (kz (Xd _) (Xd _))) (kz (Xd a) (Xd b))).mp h
def X0(Q M N:o):C:=G ((M:C)+(Q:C)^2*(kI (Q^2):C))*G ((N:C)+(Q:C)^2*(kI (Q^2):C))
lemma Dl(Q M N:o):0<=X0 Q M N:=by unfold X0;positivity
lemma FM(Q M N:o)(a:J M->Z)(b:J N->Z):ZN Q (λ_ y=>‖Qh a y*Qh b y‖)<=X0 Q M N*Zq a*Zq b:=by
 let h:=W0 Q M N a b
 let w:0<=(kI (Q^2):C):=by
  by_cases x:Q=0
  ·simp[x]
  ·exact_mod_cast(zk (qs 2 x)).le
 let z:0<=(M:C)+(Q:C)^2*(kI (Q^2):C):=by positivity
 let u:0<=(N:C)+(Q:C)^2*(kI (Q^2):C):=by positivity
 let v:(X0 Q M N*Zq a*Zq b)^2=(((M:C)+(Q:C)^2*(kI (Q^2):C))*(∑m:J M,‖a m‖^2))*(((N:C)+(Q:C)^2*(kI (Q^2):C))*(∑n:J N,‖b n‖^2)):=by
  rw[q3,q3,AB,AB];unfold X0;rw[q3,h1 z,h1 u];ring
 rw[<-v] at h
 exact(Dm (EO _ (λ_ _=>qa _)) (kz (kz (Dl _ _ _) (Xd _)) (Xd _))).mp h
lemma K3{Q:o}{f g:(q:J Q)->l Z (q.val+1)->C}(h:∀q x,f q x<=g q x):ZN Q f<=ZN Q g:=by
 apply df;intro q _;exact kw (df (λx _=>h q x)) (by positivity)
lemma Dj{Q:o} (f g:(q:J Q)->l Z (q.val+1)->C):ZN Q (λq x=>f q x+g q x)=ZN Q f+ZN Q g:=by
 simp[ZN,dP,JO]
def Qd{q M N:o}(a:J M->Z)(b:J N->Z) (t:J M->o)(x:l Z q):Z:=∑m:J M,∑n:J N,if n.val<t m then a m*b n*x (m.val:Y q)*x (n.val:Y q) else 0
lemma TH{q M N:o}(a:J M->Z)(b:J N->Z) (t:J M->o)(x:l Z q)(H:o):Qd a b t x=Qd (Zw (λm=>t m<=H) a) (Zw (λn=>n.val<H) b) t x+Qh (Zw (λm=>¬t m<=H) a) x*Qh (Zw (λn=>n.val<H) b) x+
  Qd (Zw (λm=>¬t m<=H) a) (Zw (λn=>¬n.val<H) b) t x:=by
 unfold Qd Qh;rw[dh];simp only[dE,<-dP];apply dU rfl;intro m _;apply dU rfl;intro n _
 by_cases y:t m<=H <;> by_cases z:n.val<H <;> by_cases u:n.val<t m <;>
  simp[Zw,y,z,u] <;> (try omega);ring
lemma TG{q M N L:o}(a:J M->Z)(b:J N->Z) (t:J M->o)(x:l Z q)(z:∀n,b n≠0->n.val=L):Qd a b t x=Qh (Zw (λm=>L<t m) a) x*Qh b x:=by
 unfold Qd Qh;rw[dh];simp[dE];apply dU rfl;intro m _;apply dU rfl;intro n _;by_cases y:b n=0
 ·simp[y,Zw]
 ·let u:=z n y
  by_cases v:L<t m <;> simp[Zw,u,v];ring
lemma TI(Q M N k L:o)(a:J M->Z)(b:J N->Z) (t:J M->o)(u:∀n,b n≠0->L<=n.val/\n.val<L+2^k):ZN Q (λ_ x=>‖Qd a b t x‖)<=((k:C)+1)*X0 Q M N*Zq a*Zq b:=by
 induction k generalizing L a b with
 | zero=>
  have A (q:J Q) (x:l Z (q.val+1)):=TG a b t x (λn y=>by have h:=u n y;simpa using(by omega:n.val=L))
  simp only[A,eH,uJ,qn]
  exact(FM Q M N _ _).trans (kx (kw (Bv _ _) (Dl _ _ _)) (Xd _))
 | succ k ih=>
  let H:=L+2^k
  let p:J M->Prop:=λm=>t m<=H;let r:J N->Prop:=λn=>n.val<H;let a₀:=Zw p a;let a₁:=Zw (λm=>¬p m) a;let b₀:=Zw r b;let b₁:=Zw (λn=>¬r n) b
  have d:∀n,b₀ n≠0->L<=n.val/\n.val<L+2^k:=by
   intro n y;have z:b n≠0/\n.val<H:=by dsimp[b₀,Zw,r] at y;split at y <;> simp_all
   exact⟨(u n z.1).1,z.2⟩
  have s:∀n,b₁ n≠0->H<=n.val/\n.val<H+2^k:=by
   intro n y;have z:b n≠0/\¬n.val<H:=by dsimp[b₁,Zw,r] at y;split at y <;> simp_all
   have h:=u n z.1;simp only[qy] at h;dsimp[H];omega
  have w:=K3 (Q:=Q) (f:=λ_ x=>‖Qd a b t x‖) (g:=λ_ x=>‖Qd a₀ b₀ t x‖+ ‖Qh a₁ x*Qh b₀ x‖+ ‖Qd a₁ b₁ t x‖) (λ_ x=>by rw[TH a b t x H];exact(qR _ _).trans (FK (qR _ _) _))
  rw[Dj,Dj] at w;have i:=ih L a₀ b₀ d;have S:=ih H a₁ b₁ s;have R:=FM Q M N a₁ b₀;have v:=Th p r a b
  have c:Zq a₁*Zq b₀<=Zq a*Zq b:=kv (Bv _ _) (Bv _ _) (Xd _) (Xd _)
  have j:=Dl Q M N;have F:0<=(k:C)+1:=by positivity
  have e:=kw v (kz F j);have X:=kw c j;change Zq a₀*Zq b₀+Zq a₁*Zq b₁<=_ at v
  change((k:C)+1)*X0 Q M N*(Zq a₀*Zq b₀+Zq a₁*Zq b₁)<=_ at e
  push_cast;nlinarith only[w,i,S,R,e,X]
lemma TJ(Q M N k:o)(x:N<=2^k) (a:J M->Z)(b:J N->Z)(t:J M->o):ZN Q (λ_ y=>‖Qd a b t y‖)<=((k:C)+1)*X0 Q M N*Zq a*Zq b:=by
 apply TI Q M N k 0 a b t;intro n _;exact⟨Yf _,by simpa[uJ] using n.isLt.trans_le x⟩
lemma TA(X:o)(F:o->o->Z):(∑n∈bi 1 X,∑p∈n.divisorsAntidiagonal,F p.1 p.2)= ∑d∈bi 1 X,∑m∈bi 1 (X/d),F d m:=by
 rw[U0,U0];apply Ug (λx _=>(⟨x.2.1,x.2.2⟩:(d:o)×o))
 ·rintro⟨n,d,m⟩ t
  obtain⟨k,y⟩:=dB.mp t;obtain⟨f,b⟩:=bu.mp k;obtain⟨y,i⟩:=AG.mp y;dsimp only at f b y i
  have z:0<d:=by
   by_contra Q;have u:d=0:=by omega
   simp only[u,uL] at y;omega
  have w:0< m:=by
   by_contra Q;have u:m=0:=by omega
   simp only[u,qD] at y;omega
  exact dB.mpr ⟨bu.mpr ⟨z,by nlinarith⟩,bu.mpr ⟨w,(Fa z).mpr (by nlinarith)⟩⟩
 ·rintro⟨n,d,m⟩ t ⟨c,v,j⟩ e u
  have r:(d,m)=(v,j):=by simpa using jk (λx:(d:o)×o=>(x.1,x.2)) u
  have z:d=v:=jk fH r;have w:m=j:=jk fI r
  have k:d*m=n:=(AG.mp (dB.mp t).2).1;have s:v*j=c:=(AG.mp (dB.mp e).2).1;subst v;subst j;have q:n=c:=k.symm.trans s;cases q;rfl
 ·rintro⟨d,m⟩ e
  obtain⟨z,w⟩:=dB.mp e;obtain⟨a,R⟩:=bu.mp z;obtain⟨S,g⟩:=bu.mp w;refine⟨⟨d*m,(d,m)⟩,?_,rfl⟩
  exact dB.mpr ⟨bu.mpr ⟨by nlinarith,by have h:m*d<=X:=(Fa a).mp g;nlinarith⟩,AG.mpr ⟨rfl,by positivity⟩⟩
 ·intro x _;rfl
def Zz{q:o}(X:o)(f:Zb C) (x:l Z q):Z:=∑n∈bi 1 X,(f n:Z)*x (n:Y q)
lemma BT{q:o}(X:o) (f g:Zb C)(x:l Z q):Zz X (f*g) x= ∑d∈bi 1 X,(f d:Z)*x (d:Y q)*(∑m∈bi 1 (X/d),(g m:Z)*x (m:Y q)):=by
 unfold Zz
 calc
  _=∑n∈bi 1 X,∑p∈n.divisorsAntidiagonal,(f p.1:Z)*x (p.1:Y q)*((g p.2:Z)*x (p.2:Y q)):=by
   apply dU rfl;intro n _;rw[b3];push_cast;rw[dh];apply dU rfl;intro p z;let y:p.1*p.2=n:=(AG.mp z).1;rw[<-y,eB,JM];ring
  _=_:=by rw[TA X (λd m=>(f d:Z)*x (d:Y q)*((g m:Z)*x (m:Y q)))];simp[dE,ks]
@[simp] lemma UR {q:o} (X:o) (f g:Zb C) (χ:l Z q):Zz X (f+g) χ=Zz X f χ+Zz X g χ:=by
 simp[Zz,b1,add_mul,dP]
@[simp] lemma UW {q:o} (X:o) (f g:Zb C) (χ:l Z q):Zz X (f-g) χ=Zz X f χ-Zz X g χ:=by
 unfold Zz;rw[<-dk];apply dU rfl;intro n _;change((f n-g n:C):Z)*χ (n:Y q)=_;push_cast;ring
lemma TY{q:o}(X U V:o)(x:l Z q):Zz X b6 x=Zz X (Zm U b6) x+Zz X (Zm V b2*Dr) x-Zz X (Zm V b2 *Zm U b6*b8) x+Zz X ((b2 -Zm V b2)*ZY U) x:=by
 let h:=jk (λf=>Zz X f x) (M2 U V);simpa[UR,UW,ZY,ks] using h
-- VaughanBounds
lemma Kg{N:o}(a:J N->Z){A:C}(x:0<=A)(y:∀n,‖a n‖<=A):Zq a<=G N*A:=by
 let z:Zq a^2<=(N:C)*A^2:=by
  rw[AB]
  calc
   _<=∑_n:J N,A^2:=df (λn _=>qq (qa _) (y n) 2)
   _=_:=by simp
 let u:(G (N:C))^2=(N:C):=h1 (eC _);apply(Dm (Xd _) (kz (QB _) x)).mp;simpa[q3,u] using z
def XD(V M:o):J M->Z:=λm=>if V< m.val then (b2 m.val:Z) else 0
def XP(U N:o):J N->Z:=λn=>(ZY U n.val:Z)
lemma TL(V M:o)(m:J M):‖XD V M m‖<=1:=by
 unfold XD
 split_ifs
 ·rw[Ć]
  exact_mod_cast(b0 (n:=m.val))
 ·simp
lemma TM(V M:o):Zq (XD V M)<=G M:=by
 simpa[q0] using Kg (XD V M)
  QT (TL V M)
lemma TQ(U N:o)(n:J N):‖XP U N n‖<=W N:=by
 rw[XP,bM,en,j1 (TO _ _)]
 exact(TN _ _).trans (Qq n.isLt.le)
lemma TR(U N:o):Zq (XP U N)<=G N*W N:=by
 apply Kg _ _ (TQ U N);simpa using Qq (Yf N)
lemma M5(Q X U V M N k:o)(y:N<=2^k) (p:J M->Prop)(r:J N->Prop):ZN Q (λ_ z=>‖Qd (Zw p (XD V M)) (Zw r (XP U N)) (λm=>X/m.val+1) z‖)<=((k:C)+1)*X0 Q M N*G M*(G N*W N):=by
 let h:=TJ Q M N k y (Zw p (XD V M)) (Zw r (XP U N)) (λm=>X/m.val+1)
 apply h.trans;let x:0<=((k:C)+1)*X0 Q M N:=kz (by positivity) (Dl _ _ _)
 apply kv
 ·exact kw
   ((Bv _ _).trans (TM _ _)) x
 ·exact(Bv _ _).trans (TR _ _)
 ·exact Xd _
 ·exact kz x (QB _)
lemma Bw{E:Type*}[h7 E](F:o->E)(z:F 0=0)(N:o):(∑n∈bi 1 N,F n)=∑n∈dI (N+1),F n:=by
 apply dl
 ·intro n x
  let h:=bu.mp x;exact dA.mpr (by omega)
 ·intro n x y
  let h:=dA.mp x;let v:¬(1<=n/\n<=N):=by simpa using y
  let u:n=0:=by omega
  simpa[u] using z
lemma Kk{E:Type*}[h7 E](F:o->E){N K:o}(x:K<=N):(∑n∈dI (N+1),if n<K+1 then F n else 0)= ∑n∈dI (K+1),F n:=by
 rw[<-dc];congr 1;ext n;simp[d0,dA];omega
lemma UT{q:o}(X:o) (f g:Zb C)(x:l Z q):Zz X (f*g) x=Qd (λm:J (X+1)=>(f m.val:Z))
   (λn:J (X+1)=>(g n.val:Z)) (λm=>X/m.val+1) x:=by
 rw[BT]
 rw[Bw (λd=>(f d:Z)*x (d:Y q)*(∑m∈bi 1 (X/d),(g m:Z)*x (m:Y q))) (by simp)]
 let y:Qd (λm:J (X+1)=>(f m.val:Z)) (λn:J (X+1)=>(g n.val:Z)) (λm=>X/m.val+1) x= ∑m∈dI (X+1),∑n∈dI (X+1),if n<X/m+1 then (f m:Z)*(g n:Z)*x (m:Y q)*x (n:Y q) else 0:=by
  unfold Qd
  trans ∑m:J (X+1),∑n∈dI (X+1),if n<X/m.val+1 then (f m.val:Z)*(g n:Z)*x (m.val:Y q)*x (n:Y q) else 0
  ·apply dU rfl
   intro m _;exact w2 (λn:o=>if n<X/m.val+1 then (f m.val:Z)*(g n:Z)*x (m.val:Y q)*x (n:Y q) else 0) _
  ·exact w2 (λm:o=>∑n∈dI (X+1),if n<X/m+1 then (f m:Z)*(g n:Z)*x (m:Y q)*x (n:Y q) else 0) _
 rw[y];apply dU rfl;intro m _;rw[Bw (λn=>(g n:Z)*x (n:Y q)) (by simp)];rw[<-Kk (λn=>(g n:Z)*x (n:Y q)) (eI X m)];rw[dE];apply dU rfl;intro n _
 split_ifs <;> ring
lemma Ks{q:o}(X U V:o)(y:l Z q):Zz X ((b2 -Zm V b2)*ZY U) y=Qd (XD V (X+1))
   (XP U (X+1)) (λm=>X/m.val+1) y:=by
 rw[UT];congr 1;funext m
 change(((b2 m.val:C)-(if m.val<=V then (b2 m.val:C) else 0):C):Z)=_
 by_cases x:m.val<=V
 ·simp[XD,x,JV x]
 ·simp[XD,x,kn x]
def Xh(X:o)(f:Zb C):C:=∑n∈bi 1 X,|f n|
lemma UU{q:o}(X:o) (f:Zb C)(x:l Z q):‖Zz X f x‖<=Xh X f:=by
 apply(qi _ _).trans;apply df;intro n _;rw[qT,bM,en];exact A5 (j0 _) (x.norm_le_one _)
lemma DN(X D:o)(f:Zb C){A:C} (u:0<=A)(w:∀n∈bi 1 D,|f n|<=A):Xh X (Zm D f)<=(D:C)*A:=by
 let v:Xh X (Zm D f)= ∑n∈(bi 1 X).filter (λn=>n<=D),|f n|:=by
  simp[Xh,YP,dc];apply dU rfl;intro n _
  split_ifs <;> simp
 rw[v];let y:(bi 1 X).filter (λn=>n<=D)⊆bi 1 D:=by intro n x;obtain⟨x,z⟩:=d0.mp x;exact bu.mpr ⟨(bu.mp x).1,z⟩
 calc
  _<=∑_n∈(bi 1 X).filter (λn=>n<=D),A:=df (λn x=>w n (y x))
  _=(((bi 1 X).filter (λn=>n<=D)).card:C)*A:=by simp
  _<=(D:C)*A:=by apply kx _ u;exact_mod_cast(by simpa using bn y)
lemma UV{q:o}(u:1<q){x:l Z q}(y:(uM x))(X:o)(f:Zb C):‖Zz X (f*Dr) x‖<=Xh X f*(2*W (X+1:o)*(G q*(kI q:C))):=by
 rw[BT]
 have z (d:o):(∑n∈bi 1 (X/d),(Dr n:Z)*x (n:Y q))= ∑n∈dI (X/d+1),(W n:Z)*x (n:Y q):=by
  exact Bw _ (by simp) _
 simp only[z];have h:=HE u y X X (λd=>(f d:Z));simpa only[Xh,bM,en] using h
lemma UX{q:o}(w:1<q){x:l Z q}(y:(uM x))(X:o)(f:Zb C):‖Zz X (f*(b8:Zb C)) x‖<=Xh X f*(G q*(kI q:C)):=by
 rw[BT]
 have u (d:o):(∑n∈bi 1 (X/d),((b8:Zb C) n:Z)*x (n:Y q))= ∑n∈dI (X/d+1),x (n:Y q):=by
  trans ∑n∈bi 1 (X/d),x (n:Y q)
  ·apply dU rfl
   intro n v;have z:n≠0:=by have h:=(bu.mp v).1;omega
   simp[Ms,KB z]
  ·exact Bw _ (by simpa using x.map_zero' (by omega)) _
 simp only[u];have h:=HD w y X X (λd=>(f d:Z));simpa only[Xh,bM,en] using h
lemma UZ(U V n:o)(f g:Zb C)(v:U*V<n):(Zm U f*Zm V g) n=0:=by
 rw[b3];apply da;intro p z;let u:p.1*p.2=n:=(AG.mp z).1;by_cases x:p.1<=U
 ·by_cases y:p.2<=V
  ·let h:=Un x y
   omega
  ·simp[YP,y]
 ·simp[YP,x]
lemma TU(U V n:o):
 |(Zm V (b2:Zb C)*Zm U b6) n|<=W n:=by
 rw[b3]
 calc
  _<=∑p∈n.divisorsAntidiagonal,
   |Zm V (b2:Zb C) p.1*Zm U b6 p.2|:=bl _ _
  _<=∑p∈n.divisorsAntidiagonal,b6 p.2:=by
   apply df;intro p _;rw[ho]
   let y:|Zm V (b2:Zb C) p.1|<=1:=by
    rw[YP]
    split_ifs
    ·rw[KC]
     exact_mod_cast(b0 (n:=p.1))
    ·simp
   let x:|Zm U b6 p.2|<=b6 p.2:=by
    rw[YP]
    split_ifs
    ·exact(j1 YB).le
    ·simp
   exact(kv y x (j0 _) QT).trans_eq (qn _)
  _=_:=by rw[Nat.sum_divisorsAntidiagonal' (λ_ d=>b6 d),F2]
lemma UY(D:o)(f:Zb C)(y:∀n,D<n->f n=0):Zm D f=f:=by
 ext n;by_cases x:n<=D
 ·simp[YP,x]
 ·simp[YP,x,y n (kn x)]
lemma Ma(X U:o):Xh X (Zm U b6)<=(U:C)*W U:=by
 apply DN
 ·simpa using Qq (Yf U)
 ·intro n x
  rw[j1 YB];exact b7.trans (Qq (bu.mp x).2)
lemma GS(X V:o):Xh X (Zm V (b2:Zb C))<=V:=by
 let h:=DN X V (b2:Zb C)
  QT (λn _=>by rw[KC];exact_mod_cast(b0 (n:=n)))
 simpa[q0] using h
lemma TV(X U V:o):Xh X (Zm V (b2:Zb C)*Zm U b6)<=(V*U:o)*W (V*U:o):=by
 let f:=Zm V (b2:Zb C)*Zm U b6
 let y:Zm (V*U) f=f:=UY _ _ (λn x=>UZ V U n _ _ x)
 change Xh X f<=_;rw[<-y];apply DN
 ·simpa using Qq (Yf (V*U))
 ·intro n x
  exact(TU U V n).trans (Qq (bu.mp x).2)
lemma HF{q:o}(u:1<q){y:l Z q}(x:(uM y))(X U V:o):‖Zz X b6 y‖<=(U:C)*W U+(V:C)*(2*W (X+1:o)*(G q*(kI q:C)))+((V*U:o)*W (V*U:o))*(G q*(kI q:C))+ ‖Qd (XD V (X+1))
   (XP U (X+1)) (λm=>X/m.val+1) y‖:=by
 let k:0<=(kI q:C):=mod_cast(zk (by omega:q≠0)).le
 let z:0<=G q*(kI q:C):=kz (QB _) k
 let t:0<=(2:C)*W (X+1:o)*(G q*(kI q:C)):=kz (kz (by norm_num) (ej (mod_cast(show 1<=X+1 by omega)))) z
 let v:=(UU X (Zm U b6) y).trans (Ma X U)
 let w:=(UV u x X (Zm V (b2:Zb C))).trans (kx (GS X V) t)
 let j:=(UX u x X (Zm V (b2:Zb C)*Zm U b6)).trans (kx (TV X U V) z)
 rw[TY,Ks];apply kl (qR _ _);apply jJ _ kk;apply kl (qf _ _);apply jJ _ j;exact(qR _ _).trans (jJ v w)
def QN{q:o}(X D E:o) (a b:o->Z)(x:l Z q):Z:=∑m∈bj D E,a m*x (m:Y q)*(∑n∈dI (X/m+1),b n*x (n:Y q))
lemma Gn{q:o}(X D E:o)(z:0<D) (a b:o->Z)(x:l Z q):QN X D E a b x=Qd (Zw (λm:J E=>D<=m.val) (λm=>a m.val))
   (λn:J (X/D+1)=>b n.val) (λm=>X/m.val+1) x:=by
 have v:(dI E).filter (λm=>D<=m)=bj D E:=by ext m;simp only[d0,dA,bw];omega
 have u:Qd (Zw (λm:J E=>D<=m.val) (λm=>a m.val)) (λn:J (X/D+1)=>b n.val) (λm=>X/m.val+1) x= ∑m∈dI E,∑n∈dI (X/D+1),if n<X/m+1 then (if D<=m then a m else 0)*b n*x (m:Y q)*x (n:Y q) else 0:=by
  unfold Qd Zw
  trans ∑m:J E,∑n∈dI (X/D+1),if n<X/m.val+1 then (if D<=m.val then a m.val else 0)*b n*x (m.val:Y q)*x (n:Y q) else 0
  ·apply dU rfl
   intro m _
   by_cases y:D<=m.val <;>
    simpa only[y,kf,ite_false] using (w2 (λn:o=>if n<X/m.val+1 then (if D<=m.val then a m.val else 0)*b n*x (m.val:Y q)*x (n:Y q) else 0) (X/D+1))
  ·exact w2 (λm:o=>∑n∈dI (X/D+1),if n<X/m+1 then (if D<=m then a m else 0)*b n*x (m:Y q)*x (n:Y q) else 0) _
 rw[u];unfold QN;rw[<-v,dc];apply dU rfl;intro m _;by_cases y:D<=m
 ·simp only[y,kf]
  rw[<-Kk (λn=>b n*x (n:Y q)) (U5 y z)];rw[dE];apply dU rfl;intro n _
  split_ifs <;> ring
 ·simp[y]
lemma Tw{A:Type*}[h7 A](F:o->A)(k:o):(∑m∈bj 1 (2^k),F m)= ∑j∈dI k,∑m∈bj (2^j) (2^(j+1)),F m:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[KI,<-ih,Ī]
  ·exact qm (by omega)
  ·exact qr (by omega) (Fr k)
lemma TZ(Q X U V D E k:o)(y:0<D) (u:X/D+1<=2^k):ZN Q (λ_ x=>‖QN X D E (λm=>if V< m then (b2 m:Z) else 0) (λn=>(ZY U n:Z)) x‖)<=((k:C)+1)*X0 Q E (X/D+1)*G E*(G ((X/D+1:o):C)*W ((X/D+1:o):C)):=by
 let h:=M5 Q X U V E (X/D+1) k u (λm=>D<=m.val) (λ_=>True)
 let v:Zw (λ_:J (X/D+1)=>True)
  (XP U (X/D+1))=XP U (X/D+1):=by
  funext n;simp[Zw]
 rw[v] at h
 let z:(λ(_q:J Q) (x:l Z (_q.val+1))=>‖QN X D E (λm=>if V< m then (b2 m:Z) else 0) (λn=>(ZY U n:Z)) x‖)=(λ(_q:J Q) (x:l Z (_q.val+1))=>‖Qd (Zw (λm:J E=>D<=m.val) (XD V E))
   (XP U (X/D+1)) (λm=>X/m.val+1) x‖):=by
  funext q x;rw[Gn X D E y];rfl
 rw[z];exact h
lemma Go{q:o}(X E:o)(u:X+1<=E) (a b:o->Z)(v:b 0=0)(y:l Z q):QN X 1 (X+1) a b y=QN X 1 E a b y:=by
 unfold QN;apply dl
 ·intro m x
  exact bw.mpr ⟨(bw.mp x).1,((bw.mp x).2).trans_le u⟩
 ·intro m x z
  let w:X< m:=by
   let h:=bw.mp x;let j:¬(1<=m/\m<X+1):=by simpa[bw] using z
   omega
  simp[Nat.div_eq_of_lt w,v]
lemma US{q:o}(X k:o) (z:X+1<=2^k)(f g:Zb C)(x:l Z q):Zz X (f*g) x= ∑j∈dI k,QN X (2^j) (2^(j+1))
   (λm=>(f m:Z)) (λn=>(g n:Z)) x:=by
 rw[BT]
 let y:(∑m∈bi 1 X,(f m:Z)*x (m:Y q)* ∑n∈bi 1 (X/m),(g n:Z)*x (n:Y q))=QN X 1 (X+1) (λm=>(f m:Z)) (λn=>(g n:Z)) x:=by
  unfold QN;rw[show bj 1 (X+1)=bi 1 X by ext m;simp];apply dU rfl;intro m _;rw[Bw (λn=>(g n:Z)*x (n:Y q)) (by simp)]
 rw[y,Go X (2^k) z _ _ (by simp)];exact Tw _ k
lemma M6{q:o}(X U V k:o)(u:X+1<=2^k) (y:l Z q):Zz X ((b2 -Zm V b2)*ZY U) y= ∑j∈dI k,QN X (2^j) (2^(j+1)) (λm=>if V< m then (b2 m:Z) else 0)
   (λn=>(ZY U n:Z)) y:=by
 rw[US X k u]
 let z:(λm=>(((b2 -Zm V b2):Zb C) m:Z))=(λm=>if V< m then (b2 m:Z) else 0):=by
  funext m
  change(((b2 m:C)-(if m<=V then (b2 m:C) else 0):C):Z)=_
  by_cases x:m<=V
  ·simp[x,JV x]
  ·simp[x,kn x]
 rw[z]
-- DyadicMeans
lemma Hu{x:Type*}(Q:o)(s:Zo x) (f:x->(q:J Q)->l Z (q.val+1)->C):ZN Q (λq y=>∑i∈s,f i q y)= ∑i∈s,ZN Q (f i):=by
 induction s using ı with
 | empty=>simp[ZN]
 | cons a s z ih=>
  simp only[ħ,Dj,ih]
lemma M0{q:o}(X U V D E:o) (u:E<=V+1)(z:l Z q):QN X D E (λm=>if V< m then (b2 m:Z) else 0)
  (λn=>(ZY U n:Z)) z=0:=by
 apply da;intro m x;let h:=bw.mp x;let y:¬V< m:=by omega
 simp[y]
lemma M1{q:o}(X U V D E:o) (u:0<D)(v:X/D<=U)(x:l Z q):QN X D E (λm=>if V< m then (b2 m:Z) else 0)
  (λn=>(ZY U n:Z)) x=0:=by
 apply da;intro m w;let y:D<=m:=(bw.mp w).1;let t:X/m<=U:=(U5 y u).trans v
 let k:(∑n∈dI (X/m+1),(ZY U n:Z)*x (n:Y q))=0:=by
  apply da;intro n j;let z:n<=U:=by let h:=dA.mp j;omega
  simp[TP z]
 rw[k,qD]
lemma M3{q:o}(X U V k:o)(u:X+1<=2^k) (x:l Z q):Zz X ((b2 -Zm V b2)*ZY U) x= ∑j∈(dI k).filter (λj=>V+1<2^(j+1)/\U<X/2^j),QN X (2^j) (2^(j+1)) (λm=>if V< m then (b2 m:Z) else 0)
    (λn=>(ZY U n:Z)) x:=by
 rw[M6 X U V k u];symm;apply dl (bq _ _);intro j z y;let v:¬(V+1<2^(j+1)/\U<X/2^j):=by simpa[d0,z,true_and] using y
 by_cases w:V+1<2^(j+1)
 ·exact M1 X U V (2^j) (2^(j+1))
   (qx (by omega) _) (by omega) x
 ·exact M0 X U V (2^j) (2^(j+1)) (by omega) x
lemma M4(Q X U V k:o)(y:X+1<=2^k):ZN Q (λ_ x=>‖Zz X ((b2 -Zm V b2)*ZY U) x‖)<= ∑j∈(dI k).filter (λj=>V+1<2^(j+1)/\U<X/2^j),((k:C)+1)*X0 Q (2^(j+1)) (X/2^j+1)*G ((2^(j+1):o):C)*
     (G ((X/2^j+1:o):C)*W ((X/2^j+1:o):C)):=by
 let h:=K3 (Q:=Q) (f:=λ_ x=>‖Zz X ((b2 -Zm V b2)*ZY U) x‖) (g:=λ_ x=>∑j∈(dI k).filter (λj=>V+1<2^(j+1)/\U<X/2^j),‖QN X (2^j) (2^(j+1)) (λm=>if V< m then (b2 m:Z) else 0)
    (λn=>(ZY U n:Z)) x‖) (λ_ x=>by rw[M3 X U V k y];exact qi _ _)
 rw[Hu] at h;apply h.trans;apply df;intro j _
 exact TZ Q X U V (2^j) (2^(j+1)) k (qx (by omega) _) ((Du (eI _ _) 1).trans y)
lemma Kh{a b:C}(x:0<=a)(y:0<=b):G (a+b)<=G a+G b:=by
 apply(Dm (QB _) (jb (QB _) (QB _))).mp;rw[h1 (jb x y)];nlinarith[h1 x,h1 y,QB a,QB b]
lemma Tr{m n z:C}(y:0<=m)(u:0<=n)(x:0<=z):(G (m+z)*G (n+z))*G m*G n<=m*n+G z*(m*G n+n*G m)+z*G m*G n:=by
 let h:=kv (Kh y x) (Kh u x) (QB _) (by positivity:0<=G m+G z)
 calc
  _<=((G m+G z)*(G n+G z))*G m*G n:=kx (kx h (QB _)) (QB _)
  _=(G m)^2*(G n)^2+G z*((G m)^2*G n+(G n)^2*G m)+(G z)^2*G m*G n:=by ring
  _=_:=by rw[h1 y,h1 u,h1 x]
lemma EV{a b x:C}(z:0<=a)(u:0<=b) (v:0<=x)(y:a*b<=4*x):G a*G b<=2*G x:=by
 apply(Dm (by positivity) (by positivity)).mp;rw[q3,q3,h1 z,h1 u,h1 v];norm_num;exact y
lemma Ts{m n x t z:C} (y:0<=m)(u:0<=n)(v:0<=x)(w:0<t)(e:0<=z) (j:m*n<=4*x)(c:m*t<=4*x)(d:n*t<=4*x):(G (m+z)*G (n+z))*G m*G n<=4*x+G z*(8*x/G t)+z*(2*G x):=by
 let k:=EV y u v j;let g:=EV y w.le v c;let h:=EV u w.le v d
 let r:(m*G n+n*G m)*G t<=8*x:=by
  calc
   _=(G m*G n)*(G m*G t+G n*G t):=by
    calc
     _=((G m)^2*G n+(G n)^2*G m)*G t:=by rw[h1 y,h1 u]
     _=_:=by ring
   _<=(2*G x)*(4*G x):=kv k (by linarith) (by positivity) (by positivity)
   _=_:=by nlinarith[h1 v]
 let f:m*G n+n*G m<=8*x/G t:=(kh (Uk.mpr w)).mpr r
 apply(Tr y u e).trans
 simpa[ks] using (jJ (jJ j (kw f (QB _))) (kw k e))
lemma TX(X T j:o) (z:T+1<2^(j+1))(w:T<X/2^j):(2^(j+1))*(X/2^j+1)<=4*X/\(2^(j+1))*(T+1)<=4*X/\(X/2^j+1)*(T+1)<=4*X:=by
 let u:0<2^j:=qx (by omega) _;let k:(T+1)*2^j<=X:=(Fa u).mp (by omega);let t:2^j<=X:=by nlinarith
 let v:=Nat.div_mul_le_self X (2^j);let y:2^(j+1)=2*2^j:=by rw[qy];omega
 let x:(2^(j+1))*(X/2^j+1)<=4*X:=by rw[y];nlinarith
 refine⟨x,?_,?_⟩
 ·rw[y]
  nlinarith
 ·exact(Nat.mul_le_mul_left (X/2^j+1) z.le).trans (by simpa[pV] using x)
def Ya(Q X T:o):C:=
 let z:C:=(Q:C)^2*(kI (Q^2):C)
 4*(X:C)+G z*(8*(X:C)/G (T+1:o))+z*(2*G X)
lemma B7(n:o):0<=(kI n:C):=by
 by_cases x:n=0
 ·simp[x]
 ·exact_mod_cast(zk x).le
lemma Kq(Q X T:o):0<=Ya Q X T:=by let x:=B7 (Q^2);unfold Ya;positivity
lemma TW(Q X T j:o) (x:T+1<2^(j+1))(v:T<X/2^j):X0 Q (2^(j+1)) (X/2^j+1)*G ((2^(j+1):o):C)*G ((X/2^j+1:o):C)<=Ya Q X T:=by
 obtain⟨y,z,u⟩:=TX X T j x v
 apply Ts (eC _) (eC _) (eC _) (by positivity) (kz (u3 _) (B7 _))
 ·exact_mod_cast y
 ·exact_mod_cast z
 ·exact_mod_cast u
lemma M7(Q X T k:o)(t:X+1<=2^k):ZN Q (λ_ c=>‖Zz X ((b2 -Zm T b2)*ZY T) c‖)<=(k:C)*((k:C)+1)*Ya Q X T*W (X+1:o):=by
 apply(M4 Q X T T k t).trans;let K:=((k:C)+1)*Ya Q X T*W (X+1:o)
 let z:0<=K:=kz (kz (by positivity) (Kq _ _ _)) (ej (mod_cast(show 1<=X+1 by omega)))
 apply kl (b:=∑_j∈(dI k).filter (λj=>T+1<2^(j+1)/\T<X/2^j),K)
 ·apply df
  intro j w;obtain⟨e,r⟩:=(d0.mp w).2;let u:=TW Q X T j e r;let y:W ((X/2^j+1:o):C)<=W (X+1:o):=Qq (Du (eI _ _) 1)
  let x:0<=W ((X/2^j+1:o):C):=ej (mod_cast(show 1<=X/2^j+1 by omega))
  calc
   _=((k:C)+1)*(X0 Q (2^(j+1)) (X/2^j+1)*G ((2^(j+1):o):C)*G ((X/2^j+1:o):C))*W ((X/2^j+1:o):C):=by ring
   _<=K:=kv (kw u (by positivity)) y x (kz (by positivity) (Kq _ _ _))
 ·rw[dX,qj]
  let v:(((dI k).filter (λj=>T+1<2^(j+1)/\T<X/2^j)).card:C)<=k:=mod_cast(bm (dI k) _).trans_eq (Ĳ k)
  exact(kx v z).trans_eq (by dsimp[K];ring)
lemma Ht{Q:o}{f g:(q:J Q)->l Z (q.val+1)->C} (h:∀q x,(uM x)->f q x<=g q x):ZN Q f<=ZN Q g:=by
 apply df;intro q _;apply kw _ (by positivity);apply df;intro x y;exact h q x (d0.mp y).2
lemma Hs(Q:o){A:C}(x:0<=A):ZN Q (λ_ _=>A)<=(Q:C)^2*A:=by
 calc
  _<=∑_q:J Q,(Q:C)*A:=by
   apply df;intro q _;let d:=q.val+1;let u:0<d:=by dsimp[d];omega
   let:hP d:=⟨by omega⟩;let v:0<((fK d):C):=mod_cast eT.mpr u
   let y:dp (l Z d)=(fK d):=by
    simpa[F5] using
     ww Z d
   let z:(((dn:Zo (l Z d)).filter
    uM).card:C)<=(fK d):=by
    exact_mod_cast(bm (dn:Zo (l Z d)) _).trans_eq (by rw[bo,y])
   change(d:C)/(fK d)*(∑_χ∈(dn:Zo (l Z d)).filter
    uM,A)<=_
   rw[dX,qj]
   calc
    _<=(d:C)/(fK d)*(((fK d):C)*A):=kw (kx z x) (by positivity)
    _=(d:C)*A:=by field_simp
    _<=(Q:C)*A:=kx (mod_cast(show d<=Q by dsimp[d];omega)) x
  _=_:=by simp;ring
def Qr(Q X T:o):C:=
 let K:=G Q*(1+W Q)
 (T:C)*W T+(T:C)*(2*W (X+1:o)*K)+((T*T:o)*W (T*T:o))*K
lemma QQ(n:o):0<=W (n:C):=by simpa using Qq (Yf n)
lemma Bx(Q X T:o):0<=Qr Q X T:=by let y:=QQ Q;let z:=QQ T;let u:=QQ (X+1);let x:=QQ (T*T);unfold Qr;positivity
lemma JZ{q Q:o}(x:q<=Q):G q*(kI q:C)<=G Q*(1+W Q):=by
 apply kv (YE (mod_cast x)) ((kU q).trans (jJ kk (Qq x))) (B7 _) (QB _)
lemma HG{q Q:o}(u:1<q)(z:q<=Q){y:l Z q}(x:(uM y))(X T:o):‖Zz X b6 y‖<=Qr Q X T+ ‖Zz X ((b2 -Zm T b2)*ZY T) y‖:=by
 rw[Ks];apply(HF u x X T T).trans;apply FK;unfold Qr;apply jJ
 ·apply ja
  exact kw (kw (JZ z) (kz (by norm_num) (QQ _))) (eC _)
 ·exact kw (JZ z)
   (kz (eC _) (QQ _))
lemma WV(Q X T k:o)(u:X+1<=2^k):ZN Q (λq x=>if 1<q.val+1 then
  ‖Zz X b6 x‖ else 0)<=(Q:C)^2*Qr Q X T+(k:C)*((k:C)+1)*Ya Q X T*W (X+1:o):=by
 let h:=Ht (Q:=Q) (f:=λq x=>if 1<q.val+1 then ‖Zz X b6 x‖ else 0) (g:=λ_ x=>Qr Q X T+ ‖Zz X ((b2 -Zm T b2)*ZY T) x‖) (λq x z=>by
   by_cases y:1<q.val+1
   ·rw[kY y]
    exact HG y (by omega) z X T
   ·rw[kX y]
    exact jb (Bx _ _ _) (qa _))
 rw[Dj] at h
 exact h.trans (jJ (Hs _ (Bx _ _ _)) (M7 Q X T k u))
lemma HC{q:o}(v:1<q){y:l Z q}(x:(uM y)):y≠1:=by
 let:hP q:=⟨by omega⟩;intro u;let z:=x;rw[l.isPrimitive_def,u,uV] at z;omega
lemma Hh{q:o}(X:o)(x:l Z q):XB (X:C) x=Zz X b6 x:=by
 let y:bk 0 X=bi 1 X:=by ext n;simp;omega
 simp[XB,Zz,eM,y,kt]
lemma Hx(X:o){q:o}(z:1<q):Qc (X:C) q= ∑y∈(dn:Zo (l Z q)).filter uM,‖Zz X b6 y‖:=by
 apply dU rfl;intro y x;rw[ZG,kX (HC z (d0.mp x).2),uD,Hh]
lemma Tv{A:Type*}[h7 A](F:o->A)(Q:o):(∑d∈bi 1 Q,F d)=∑q:J Q,F (q.val+1):=by
 apply Ug (λd x=>(⟨d-1,by let h:=bu.mp x;omega⟩:J Q))
 ·intro d x
  exact dC _
 ·intro a y b z u
  let v:=jk wn u;let w:=bu.mp y;let j:=bu.mp z;dsimp at v;omega
 ·intro q _
  refine⟨q.val+1,bu.mpr ⟨by omega,by omega⟩,?_⟩;apply wf;simp
 ·intro d x
  let h:=bu.mp x;simp[show d-1+1=d by omega]
lemma Wn(Q X T k R:o)(t:1<=R) (w:X+1<=2^k):(R:C)*(∑d∈bk R Q,Qc (X:C) d/((fK d):C))<=(Q:C)^2*Qr Q X T+(k:C)*((k:C)+1)*Ya Q X T*W (X+1:o):=by
 have v:(bi 1 Q).filter (λd=>R<d)=bk R Q:=by ext d;simp only[d0,bu,bx];omega
 have u:(∑d∈bk R Q,Qc (X:C) d/((fK d):C))= ∑q:J Q,if R<q.val+1 then Qc (X:C) (q.val+1)/((q.val+1).totient:C) else 0:=by
  rw[<-v,dc,Tv]
 rw[u,dE]
 apply kl (b:=ZN Q (λq z=>if 1<q.val+1 then
  ‖Zz X b6 z‖ else 0))
 ·apply df
  intro q _;by_cases x:R<q.val+1
  ·have y:1<q.val+1:=by omega
   simp only[kY x,kY y];rw[<-Hx X y];have j:(R:C)<=q.val+1:=by exact_mod_cast x.le
   calc
    _<=((q.val+1:o):C)*(Qc (X:C) (q.val+1)/((q.val+1).totient:C)):=kx (by exact_mod_cast x.le) (k2 (K4 _ _) (eC _))
    _=_:=by ring
  ·simp only[kX x,qD]
   apply kz (by positivity);apply dj;intro z _
   split_ifs <;> positivity
 ·exact WV Q X T k w
lemma TS{Q P:o}(x:Q<=P)(X T:o):Qr Q X T<=Qr P X T:=by
 let y:G Q*(1+W Q)<=G P*(1+W P):=kv (YE (mod_cast x)) (jJ kk (Qq x)) (by let h:=QQ Q;positivity) (QB _)
 unfold Qr
 exact jJ (jJ kk (kw (kw y (kz (by norm_num) (QQ _))) (eC _))) (kw y (kz (eC _) (QQ _)))
def QK(Q:o):C:=1+W (Q^2:o)
lemma DT(Q:o):0<QK Q:=by unfold QK;let h:=QQ (Q^2);linarith
lemma Wm{q Q:o}(x:q<=Q):(kI (q^2):C)<=QK Q:=by
 exact(kU _).trans (jJ kk (Qq (U3 x 2)))
def QM(Q X T R k:o):C:=2*(Q:C)*Qr Q X T+((k:C)*((k:C)+1)*W (X+1:o))*(4*(X:C)/(R:C)+16*G (QK Q)*(X:C)/G (T+1:o)+4*(Q:C)*QK Q*G X)
lemma N4(Q X T R k:o):0<=QM Q X T R k:=by
 let z:=Bx Q X T;let x:=(DT Q).le;let y:=QQ (X+1);unfold QM;positivity
lemma TK(Q X T D:o)(j:1<=D)(x:2*D<=Q):Ya (2*D) X T<=(D:C)*(4*(X:C)/(D:C)+16*G (QK Q)*(X:C)/G (T+1:o)+4*(Q:C)*QK Q*G X):=by
 let H:=QK Q;let k:0<=H:=(DT Q).le;let w:0<(D:C):=mod_cast(show 0<D by omega)
 let z:2*(D:C)<=Q:=mod_cast x
 let y:((2*D:o):C)^2*(kI ((2*D)^2):C)<=((2*D:o):C)^2*H:=kw (Wm x) (u3 _)
 let v:G (((2*D:o):C)^2*(kI ((2*D)^2):C))<=((2*D:o):C)*G H:=by
  apply(YE y).trans_eq;rw[Fn (u3 _),Uq (eC _)]
 let u:(((2*D:o):C)^2*H)*(2*G X)<=(D:C)*(4*(Q:C)*H*G X):=by
  calc
   _=(2*(D:C))*(4*(D:C)*H*G X):=by push_cast;ring
   _<=(Q:C)*(4*(D:C)*H*G X):=kx z (by positivity)
   _=_:=by ring
 unfold Ya
 calc
  _<=4*(X:C)+(((2*D:o):C)*G H)*(8*(X:C)/G (T+1:o))+((((2*D:o):C)^2*H)*(2*G X)):=jJ (jJ kk (kx v (by positivity))) (kx y (by positivity))
  _<=4*(X:C)+(((2*D:o):C)*G H)*(8*(X:C)/G (T+1:o))+(D:C)*(4*(Q:C)*H*G X):=jJ kk u
  _=_:=by
   change _=(D:C)*(4*(X:C)/(D:C)+16*G H*(X:C)/G (T+1:o)+4*(Q:C)*H*G X)
   push_cast;field_simp;ring
-- ConductorBounds
lemma Wl(Q X T k D:o)(y:1<=D) (x:2*D<=Q)(t:X+1<=2^k):(∑d∈bk D (2*D),Qc (X:C) d/((fK d):C))<=QM Q X T D k:=by
 let w:0<(D:C):=mod_cast(show 0<D by omega)
 let e:((2*D:o):C)<=Q:=mod_cast x
 let z:(((2*D:o):C)^2)<=((2*D:o):C)*(Q:C):=by nlinarith[show(0:C)<=((2*D:o):C) from eC _]
 let u:(((2*D:o):C)^2)*Qr (2*D) X T<=(D:C)*(2*(Q:C)*Qr Q X T):=by
  calc
   _<=(((2*D:o):C)^2)*Qr Q X T:=kw (TS x X T) (u3 _)
   _<=(((2*D:o):C)*(Q:C))*Qr Q X T:=kx z (Bx _ _ _)
   _=_:=by push_cast;ring
 let v:=TK Q X T D y x;let j:0<=(k:C)*((k:C)+1)*W (X+1:o):=by let h:=QQ (X+1);positivity
 let h:=(Wn (2*D) X T k D y t).trans (jJ u (by convert kw v j using 1;ring))
 apply(JP w).mp;convert h using 1;unfold QM;ring
lemma N2(Q X T k:o){R D:o} (u:1<=R)(y:R<=D):QM Q X T D k<=QM Q X T R k:=by
 let x:4*(X:C)/(D:C)<=4*(X:C)/(R:C):=
  YR (by positivity) (mod_cast(show 0< R by omega)) (mod_cast y)
 let z:0<=(k:C)*((k:C)+1)*W (X+1:o):=by let h:=QQ (X+1);positivity
 unfold QM
 exact jJ kk (kw (jJ (jJ x kk) kk) z)
lemma Tx{A:Type*}[h7 A](F:o->A)(r n:o):(∑d∈bk (2^r) (2^(r+n)),F d)= ∑j∈dI n,∑d∈bk (2^(r+j)) (2^(r+j+1)),F d:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[KI,<-ih]
  exact(ĩ F (show 2^r<=2^(r+n) from
   qr (by omega) (by omega))
   (show 2^(r+n)<=2^(r+n+1) from qr (by omega) (by omega))).symm
lemma N5(X T k r n:o)(u:X+1<=2^k):(∑d∈bk (2^r) (2^(r+n)),Qc (X:C) d/((fK d):C))<=(n:C)*QM (2^(r+n)) X T (2^r) k:=by
 rw[Tx]
 calc
  _<=∑_j∈dI n,QM (2^(r+n)) X T (2^r) k:=by
   apply df;intro j z;let v:=dA.mp z;let y:1<=2^(r+j):=qm (by omega);let x:2^(r+j+1)=2*2^(r+j):=by rw[qy];omega
   rw[x];apply(Wl (2^(r+n)) X T k (2^(r+j)) y ?_ u).trans
   ·exact N2 _ _ _ _ (qm (by omega))
     (qr (by omega) (by omega))
   ·rw[<-x]
    exact qr (by omega) (by omega)
  _=_:=by simp
lemma WL(X T k r n:o)(v:X+1<=2^k):(∑q∈bi 1 (2^(r+n)),(Q1 (X:C) q:C))<=((∑d∈bi 1 (2^r),Qc (X:C) d/((fK d):C))+(n:C)*QM (2^(r+n)) X T (2^r) k)*(kI (2^(r+n)):C)^2+
  ((2^(r+n):o):C)*(p3 2 X:C)*W (2^(r+n):o):=by
 have e:2^r<=2^(r+n):=qr (by omega) (by omega)
 have t:1<=2^r:=qm (by omega);have u:bi 1 (2^(r+n))=bi 1 (2^r)∪bk (2^r) (2^(r+n)):=by ext d;simp only[bu,U8,bx];omega
 have z:Disjoint (bi 1 (2^r)) (bk (2^r) (2^(r+n))):=by apply bp.mpr;intro d x y;have w:=bu.mp x;have j:=bx.mp y;omega
 have h:=WK (X:C) (2^(r+n));simp only[eM] at h;apply h.trans;rw[u,U7 z]
 exact jJ (kx (jJ kk (N5 X T k r n v)) (u3 _)) kk
lemma WM(X T k r n Q:o) (y:X+1<=2^k)(x:Q<=2^(r+n)):(∑q∈bi 1 Q,(Q1 (X:C) q:C))<=((∑d∈bi 1 (2^r),Qc (X:C) d/((fK d):C))+(n:C)*QM (2^(r+n)) X T (2^r) k)*(kI (2^(r+n)):C)^2+
  ((2^(r+n):o):C)*(p3 2 X:C)*W (2^(r+n):o):=by
 apply kl ?_ (WL X T k r n y);apply dg
 ·intro q z
  let h:=bu.mp z;exact bu.mpr ⟨h.1,h.2.trans x⟩
 ·intro q _ _
  exact e0 _
lemma WI(x:C)(q:o):(Q1 x q:C)<=(Q1 (⌊x⌋₊:C) q:C)+
  |x-(⌊x⌋₊:C)|/((fK q):C):=by
 let z:0<=(Q1 (⌊x⌋₊:C) q:C)+|x-(⌊x⌋₊:C)|/((fK q):C):=by positivity
 change(Q1 x q:C)<=((⟨(Q1 (⌊x⌋₊:C) q:C)+|x-(⌊x⌋₊:C)|/((fK q):C),z⟩:NNReal):C)
 apply dy.mpr;apply dm;intro c u
 split_ifs with y
 ·apply dy.mp
  change |XO b6 ⌊x⌋₊ q c-x/(fK q)|<=_
  calc
   _<=|XO b6 ⌊x⌋₊ q c-(⌊x⌋₊:C)/(fK q)|+
    |(⌊x⌋₊:C)/(fK q)-x/(fK q)|:=abs_sub_le _ _ _
   _<=(Q1 (⌊x⌋₊:C) q:C)+|x-(⌊x⌋₊:C)|/((fK q):C):=by apply jJ (WF ⌊x⌋₊ (dA.mp u) y);rw[<-sub_div,FI,j1 (show(0:C)<=(fK q) from eC _),UO]
 ·exact bot_le
lemma TB(x:C)(Q:o):(∑q∈bi 1 Q,(Q1 x q:C))<=(∑q∈bi 1 Q,(Q1 (⌊x⌋₊:C) q:C))+
   |x-(⌊x⌋₊:C)| *(kI Q:C)^2:=by
 apply(df (λq _=>WI x q)).trans;rw[dP];apply jJ kk
 calc
  _ = |x-(⌊x⌋₊:C)| *(∑q∈bi 1 Q,(1:C)/((fK q):C)):=by rw[dE];apply dU rfl;intro q _;ring
  _<=_:=kw (Kl Q) (j0 _)
lemma TC{x:C}(u:0<=x)(Q:o):(∑q∈bi 1 Q,(Q1 x q:C))<=(∑q∈bi 1 Q,(Q1 (⌊x⌋₊:C) q:C))+(kI Q:C)^2:=by
 apply(TB x Q).trans;apply jJ kk;let y:0<=x-(⌊x⌋₊:C):=uC.mpr (eL u);let z:|x-(⌊x⌋₊:C)|<=1:=by rw[j1 y];let h:=eQ x;linarith
 simpa[qn] using kx z (u3 (kI Q:C))
def FF:Prop:=∀A B:C,0<A->0<B->∃M:C,0<M/\∃x₀:C,1<x₀/\∀x:C,x₀<=x->∀d:o,0<d->(d:C)<=(W x)^B->∀ y:l Z d,(uM y)->‖ZG x y‖<=M*x*(W x)^(-A)
lemma Hw{x M:C}(w:0<=M){d:o}(j:0<d) (h:∀ y:l Z d,(uM y)->‖ZG x y‖<=M):Qc x d/((fK d):C)<=M:=by
 let:hP d:=⟨by omega⟩;let v:0<((fK d):C):=mod_cast eT.mpr j
 let u:dp (l Z d)=(fK d):=by
  simpa[F5] using
   ww Z d
 apply(jx v).mpr
 calc
  _<=∑_χ∈(dn:Zo (l Z d)).filter
   uM,M:=by
   exact df (λy z=>h y (d0.mp z).2)
  _<=∑_χ:l Z d,M:=dg (bq _ _) (λ_ _ _=>w)
  _=_:=by simp[u,kt]
lemma Tq{x M:C}(u:0<=M)(R:o) (h:∀d:o,0<d->d<=R->∀ y:l Z d,(uM y)->‖ZG x y‖<=M):(∑d∈bi 1 R,Qc x d/((fK d):C))<=(R:C)*M:=by
 calc
  _<=∑_d∈bi 1 R,M:=by apply df;intro d v;obtain⟨w,z⟩:=bu.mp v;exact Hw u (by omega) (h d (by omega) z)
  _=_:=by simp
def X8(x:C):o:=p3 2 ⌊x⌋₊+1
lemma J8:FE X8:=by intro x y z;exact Du (Uc (Fl z)) 1
lemma E0{x:C}(v:1<=x):x<((2^(X8 x):o):C)/\((2^(X8 x):o):C)<=2*x:=by
 let w:0 < ⌊x⌋₊:=Nat.floor_pos.mpr v
 let z:=Nat.lt_pow_succ_log_self (by norm_num:1<2) ⌊x⌋₊;let y:=Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0);constructor
 ·apply(eQ x).trans_le
  exact_mod_cast z
 ·unfold X8
  rw[qy];push_cast
  let u:((2^(p3 2 ⌊x⌋₊):o):C)<=x:=(mod_cast y:((2^(p3 2 ⌊x⌋₊):o):C)<=⌊x⌋₊).trans (eL (by linarith))
  push_cast at u;nlinarith
lemma Dc{X:o}(x:2<=X):W (X+1:o)<=2*W (X:C):=by
 let y:(2:C)<=X:=mod_cast x
 calc
  _<=W ((X:C)^2):=eh (by positivity) (by push_cast;nlinarith)
  _=_:=by rw[bQe];ring
lemma Kr{X:o}(x:2<=X)(u:1<=W (X:C)):X+1<=2^(X8 (X+1:o))/\(X8 (X+1:o):C)<=6*W (X:C):=by
 constructor
 ·exact_mod_cast(E0 (show(1:C)<=(X+1:o) by exact_mod_cast(by omega:1<=X+1))).1.le
 ·rw[X8,eM]
  push_cast;have y:=ō (X+1) 2;have z:(1:C)/2<=W 2:=by linarith[ő]
  have v:W (X+1:o)/W 2<=4*W (X:C):=by apply(jx (ek (by norm_num:(1:C)<2))).mpr;have h:=Dc x;nlinarith
  norm_num only[ŏ,eE] at y;linarith
lemma TT{Q X T:o}(r:2<=X) (n:1<=W (X:C))(t:Q<=X) (e:(Q:C)<=4*(X:C)^(1/2:C)) (u:(T:C)<=(X:C)^(1/16:C)):Qr Q X T<=32*(X:C)^(3/8:C)*(W (X:C))^2:=by
 let x:C:=X;let L:C:=W x;let z:1<=x:=by dsimp[x];exact_mod_cast(by omega:1<=X)
 let y:0<x:=km uK z;let b:0<=L:=by dsimp[L,x];linarith
 let v:(T:C)<=x:=u.trans (by
  simpa[ew] using Q4 z (by norm_num:(1/16:C)<=1))
 let w:W (T:C)<=L:=Qq (by change(T:C)<=(X:C) at v;exact_mod_cast v);let c:W (Q:C)<=L:=Qq t;let g:W (X+1:o)<=2*L:=Dc r
 let j:G Q<=2*x^(1/4:C):=by
  apply(YE e).trans_eq;rw[Fn (by norm_num:(0:C)<=4),h4,h4,<-Fo y.le]
  norm_num
 let p:G Q*(1+W Q)<=4*x^(1/4:C)*L:=by
  calc
   _<=(2*x^(1/4:C))*(2*L):=kv j (by dsimp[L,x] at *;linarith) (by let m:=QQ Q;linarith) (by positivity)
   _=_:=by ring
 let d:((T*T:o):C)<=x^(1/8:C):=by
  calc
   _=(T:C)^2:=by push_cast;ring
   _<=(x^(1/16:C))^2:=qq (eC T) u 2
   _=_:=by rw[<-et,<-Fo y.le];norm_num
 let f:W (T*T:o)<=2*L:=by
  calc
   _=2*W (T:C):=by rw[eB,<-pow_two,bQe];norm_num
   _<=_:=by linarith
 let k:x^(1/16:C)<=x^(3/8:C):=Q4 z (by norm_num)
 let h:x^(5/16:C)<=x^(3/8:C):=Q4 z (by norm_num)
 let q:(T:C)*W T<=x^(3/8:C)*L^2:=by
  calc
   _<=x^(3/8:C)*L:=kv (u.trans k) w (QQ _) (by positivity)
   _<=_:=kw (by dsimp[L,x] at *;nlinarith) (by positivity)
 let s:(T:C)*(2*W (X+1:o)*(G Q*(1+W Q)))<=16*x^(3/8:C)*L^2:=by
  calc
   _<=x^(1/16:C)*(2*(2*L)*(4*x^(1/4:C)*L)):=by gcongr
   _=16*x^(5/16:C)*L^2:=by rw[show(5/16:C)=1/16+1/4 by norm_num,ep y];ring
   _<=_:=by gcongr
 let a:(((T*T:o):C)*W (T*T:o))*(G Q*(1+W Q))<=8*x^(3/8:C)*L^2:=by
  calc
   _<=(x^(1/8:C)*(2*L))*(4*x^(1/4:C)*L):=by gcongr
   _=_:=by rw[show(3/8:C)=1/8+1/4 by norm_num,ep y];ring
 unfold Qr;dsimp only;change _<=32*x^(3/8:C)*L^2;nlinarith[kz (ev y.le (3/8:C)) (u3 L)]
lemma FX{Q X:o}(x:Q<=X) (y:1<=W (X:C)):QK Q<=3*W (X:C):=by
 unfold QK;rw[eG,bQe];let h:=Qq x;norm_num only[eE];linarith
lemma Tt{Q X:o}(y:Q<=X) (x:1<=W (X:C)):G (QK Q)<=2*W (X:C):=by
 apply(YE (FX y x)).trans;apply(Ff (by linarith)).mpr;nlinarith
lemma Tf{x L a b c:C}(z:0<x)(y:0< L)(h:L^a<=x^b):x^(1-b)*L^c<=x*L^(c-a):=by
 calc
  _=(x^(1-b)*L^(c-a))*L^a:=by rw[ks,<-ep y,u4]
  _<=(x^(1-b)*L^(c-a))*x^b:=kw h (by positivity)
  _=_:=by rw[mul_right_comm,<-ep z,u4,ew]
lemma EU{x L a b y z c:C} (v:1<=x)(u:1<=L)(h:L^a<=x^b)(w:y<=a)(j:b<=z):x^(1-z)*L^c<=x*L^(c-y):=Tf (km uK v) (km uK u) ((Q4 u w).trans (h.trans (Q4 v j)))
lemma J9(a:C){s:C}(y:0< s):∀ᶠ x:C in bg,(W x)^a<=x^s:=by
 filter_upwards[(isLittleO_log_rpow_rpow_atTop a y).bound (by norm_num:(0:C)<1),bh (1:C)] with x h z
 simpa[en,j1 (ev (ej z) _),j1 (ev (by linarith:0<=x) _),qn] using h
lemma N3{Q X T R k:o}{A:C} (N:0<A)(r:2<=X)(v:1<=W (X:C))(j:Q<=X) (m:(Q:C)<=4*(X:C)^(1/2:C)*(W (X:C))^(-A-10)) (e:(W (X:C))^(A+10)<=(R:C)) (M:(k:C)<=6*W (X:C)) (i:(T:C)<=(X:C)^(1/16:C))
 (f:(X:C)^(1/32:C)<=G (T+1:o))(t:(W (X:C))^(A+10)<=(X:C)^(1/32:C)):QM Q X T R k<=8000*(X:C)*(W (X:C))^(-A-3):=by
 let x:C:=X;let L:C:=W x;let w:1<=x:=by dsimp[x];exact_mod_cast(by omega:1<=X)
 let u:0<x:=km uK w;let y:1<=L:=v;let z:0< L:=km uK y
 let d:L^(-A-10)<=1:=by
  simpa[Fk] using Q4 y (show -A-10<=0 by linarith)
 let q:(Q:C)<=4*x^(1/2:C):=by apply m.trans;exact(kw d (by positivity)).trans_eq (q0 _)
 let B:=Bx Q X T;let E:=(DT Q).le;let V:=TT r v j q i
 let g:x^(7/8:C)*L^2<=x*L^(-A-3):=by
  convert EU (c:=2) w y t (show A+5<=A+10 by linarith) (show(1/32:C)<=1/8 by norm_num) using 1 <;> norm_num
  all_goals ring_nf
  all_goals simp
 let F:2*(Q:C)*Qr Q X T<=256*x*L^(-A-3):=by
  calc
   _<=2*(4*x^(1/2:C))*(32*x^(3/8:C)*L^2):=by gcongr
   _=256*(x^(7/8:C)*L^2):=by rw[show(7/8:C)=1/2+3/8 by norm_num,ep u];ring
   _<=_:=by nlinarith[g]
 let b:(k:C)*((k:C)+1)*W (X+1:o)<=84*L^3:=by
  calc
   _<=(6*L)*(7*L)*(2*L):=by
    gcongr
    ·dsimp[L,x] at *;linarith
    ·exact Dc r
   _=_:=by ring
 let K:0<(R:C):=(ez z _).trans_le e
 let a:4*x/(R:C)<=4*x*L^(-A-6):=by
  calc
   _<=4*x/L^(A+10):=YR (by positivity) (ez z _) e
   _=4*x*L^(-A-10):=by rw[show -A-10=-(A+10) by ring,eu z.le,jq]
   _<=_:=kw (Q4 y (by linarith)) (by positivity)
 let s:x^(31/32:C)*L<=x*L^(-A-6):=by
  convert EU (c:=1) w y t (show A+7<=A+10 by linarith) (EI (1/32:C)) using 1 <;> norm_num
  all_goals ring_nf
  all_goals simp
 let p:16*G (QK Q)*x/G (T+1:o)<=32*x*L^(-A-6):=by
  calc
   _<=16*(2*L)*x/x^(1/32:C):=by apply WB (by positivity) ?_ (ez u _) f;gcongr;exact Tt j v
   _=32*(x^(31/32:C)*L):=by rw[show(31/32:C)=1-1/32 by norm_num,h0 u,ew];ring
   _<=_:=by nlinarith[s]
 let n:4*(Q:C)*QK Q*G X<=48*x*L^(-A-6):=by
  calc
   _<=4*(4*x^(1/2:C)*L^(-A-10))*(3*L)*x^(1/2:C):=by rw[h4];gcongr;exact FX j v
   _=48*x*L^(-A-9):=by
    rw[show -A-9=(-A-10)+1 by ring,ep z,ew];let S:x^(1/2:C)*x^(1/2:C)=x:=by rw[<-ep u];norm_num
    calc
     _=48*(x^(1/2:C)*x^(1/2:C))*(L^(-A-10)*L):=by ring
     _=_:=by rw[S]
   _<=_:=kw (Q4 y (by linarith)) (by positivity)
 let h:=jJ (jJ a p) n
 let H:((k:C)*((k:C)+1)*W (X+1:o))*(4*x/(R:C)+16*G (QK Q)*x/G (T+1:o)+4*(Q:C)*QK Q*G X)<=7056*x*L^(-A-3):=by
  calc
   _<=(84*L^3)*(84*x*L^(-A-6)):=by apply kv b (by linarith[h]) (by positivity) (by positivity)
   _=_:=by rw[show -A-3=(-A-6)+3 by ring,ep z];norm_num;ring
 unfold QM;change _<=8000*x*L^(-A-3);nlinarith[q2 u (ez z (-A-3))]
-- LogParameters
lemma WP{A:C}(P:0<A){X:o} (E:16<=X)(hL:2<=W (X:C)) (f:(W (X:C))^(A+10)<=(X:C)^(1/32:C)):∃T k r n:o,X+1<=2^k/\2*(X:C)^(1/2:C)*(W (X:C))^(-A-10)<=((2^(r+n):o):C)/\2^(r+n)<=X/\
  ((2^(r+n):o):C)<=4*(X:C)^(1/2:C)*(W (X:C))^(-A-10)/\(W (X:C))^(A+10)<=((2^r:o):C)/\((2^r:o):C)<=2*(W (X:C))^(A+10)/\(n:C)<=6*W (X:C)/\(k:C)<=6*W (X:C)/\(T:C)<=(X:C)^(1/16:C)/\
  (X:C)^(1/32:C)<=G (T+1:o):=by
 let x:C:=X;let L:C:=W x;let B:C:=A+10
 let y:C:=2*x^(1/2:C)*L^(-B);let T:o:=⌊x^(1/16:C)⌋₊;let k:o:=X8 (X+1:o);let r:o:=X8 (L^B);let m:o:=X8 y;let M:(16:C)<=x:=by dsimp[x];exact_mod_cast E
 let H:1<=x:=by linarith
 let u:0<x:=by linarith
 let g:1<=L:=by dsimp[L,x];linarith
 let h:0< L:=by linarith
 let b:0<B:=by dsimp[B];linarith
 let e:1<=L^B:=Xn g b.le;let q:L^(-B)<=1:=by simpa[Fk] using Q4 g (neg_nonpos.mpr b.le)
 let F:L^B*L^B<=x^(1/2:C):=by
  calc
   _<=x^(1/32:C)*x^(1/32:C):=kv f f (by positivity) (by positivity)
   _=x^(1/16:C):=by rw[<-ep u];norm_num
   _<=_:=Q4 H (by norm_num)
 let V:-B= -A-10:=by dsimp[B];ring
 let c:y=2*(X:C)^(1/2:C)*(W (X:C))^(-A-10):=by simp[y,V,L,x]
 let t:L^B<=y:=by
  let K:L^B*L^(-B)=1:=by rw[<-ep h];simp
  calc
   _=(L^B*L^B)*L^(-B):=by rw[ks,K,q0]
   _<=x^(1/2:C)*L^(-B):=kx F (by positivity)
   _<=y:=by dsimp[y];nlinarith[kz (ev u.le (1/2:C)) (ev h.le (-B))]
 let Q:1<=y:=e.trans t;let S:r<=m:=J8 t;let d:=E0 e;let w:=E0 Q
 let a:4*x^(1/2:C)<=x:=by
  rw[<-h4];let hs:G x<=x/4:=by apply(Ff (by positivity)).mpr;nlinarith
  linarith
 let p:2*y<=x:=by
  calc
   _=4*x^(1/2:C)*L^(-B):=by dsimp[y];ring
   _<=4*x^(1/2:C):=(kw q (by positivity)).trans_eq (q0 _)
   _<=_:=a
 let s:2^m<=X:=by let z:((2^m:o):C)<=(X:C):=w.2.trans p;exact_mod_cast z
 let i:y<=(X+1:o):=by
  let U:0<=y:=by positivity
  let D:y<=x:=by linarith
  push_cast;change y<=x+1;linarith
 let R:m<=k:=J8 i
 let v:=Kr (show 2<=X by omega) (show 1<=W (X:C) by linarith);let j:r+(m-r)=m:=e7 S;refine⟨T,k,r,m-r,v.1,?_,?_,?_,?_,?_,?_,v.2,?_,?_⟩
 ·rw[j,<-c]
  exact w.1.le
 ·simpa[j] using s
 ·rw[j]
  calc
   _<=2*y:=w.2
   _=_:=by rw[c];ring
 ·exact d.1.le
 ·exact d.2
 ·exact(mod_cast(Uz m r).trans R:((m-r:o):C)<=k).trans v.2
 ·exact eL (ev u.le _)
 ·let N:=(eQ (x^(1/16:C))).le
  let z:=YE N;change G (x^(1/16:C))<=G ((T:C)+1) at z;rw[h4,<-Fo u.le] at z;norm_num at z;simpa[Nat.cast_add,eF] using z
lemma WN{A M:C}(f:0<A)(hM:0<=M){X Q:o}(hX:16<=X)(g:2<=W (X:C)) (e:(W (X:C))^(A+10)<=(X:C)^(1/32:C)) (D:(Q:C)<=2*(X:C)^(1/2:C)*(W (X:C))^(-A-10)) (N:∀d:o,0<d->(d:C)<=(W (X:C))^(A+11)->
  ∀ u:l Z d,(uM u)->‖ZG (X:C) u‖<=M*(X:C)*(W (X:C))^(-2*A-14)):(∑q∈bi 1 Q,(Q1 (X:C) q:C))<=(8*M+192024)*(X:C)*(W (X:C))^(-A):=by
 obtain⟨T,k,r,n,hk,B,v,U,K,t,hn,H,hT,b⟩:=WP f hX g e
 let P:o:=2^(r+n);let R:o:=2^r;let x:C:=X;let L:C:=W x;let c:1<=x:=by dsimp[x];exact_mod_cast(by omega:1<=X)
 let hx:0<x:=km uK c;let z:1<=L:=by dsimp[L,x];linarith
 let y:0< L:=km uK z;let h:Q<=P:=by change Q<=2^(r+n);exact_mod_cast D.trans B
 let hH:(kI P:C)<=2*L:=Jj v z;let j:(kI P:C)^2<=4*L^2:=by nlinarith[B7 P]
 let i:(∑d∈bi 1 R,Qc x d/((fK d):C))<=(R:C)*(M*x*L^(-2*A-14)):=by
  apply Tq (by positivity);intro d hd s u w;apply N d hd ?_ u w
  calc
   (d:C)<=R:=mod_cast s
   _<=2*L^(A+10):=t
   _<=L*L^(A+10):=kx g (by positivity)
   _=L^(A+11):=by rw[show A+11=1+(A+10) by ring,ep y 1 (A+10),ew]
 let S:(∑d∈bi 1 R,Qc x d/((fK d):C)) *(kI P:C)^2<=8*M*x*L^(-A):=by
  calc
   _<=(2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):=by
    apply kv (i.trans (kx t (by positivity))) j (u3 _) (by positivity)
   _=8*M*x*L^(-A-2):=by
    conv_rhs=>rw[show -A-2=(A+10)+(-2*A-14)+2 by ring,ep y,ep y,Ul]
    ring
   _<=_:=kw (Q4 z (by linarith)) (by positivity)
 let E:=N3 f (show 2<=X by omega) z v
  U K H hT b e
 let m:((n:C)*QM P X T R k)*(kI P:C)^2<=192000*x*L^(-A):=by
  calc
   _<=((6*L)*(8000*x*L^(-A-3)))*(4*L^2):=by
    apply kv (kv hn E (N4 _ _ _ _ _) (by positivity))
     j (u3 _) (by positivity)
   _=_:=by
    conv_rhs=>rw[show -A=(-A-3)+1+2 by ring,ep y,ep y,ew,Ul]
    ring
 let Ia:(p3 2 X:C)<=6*L:=by
  let p:p3 2 X<=X8 (X+1:o):=by unfold X8;rw[eM];exact(Uc (Fr X)).trans (Fr _)
  exact(mod_cast p:(p3 2 X:C)<=(X8 (X+1:o):C)).trans (Kr (show 2<=X by omega) z).2
 let Ib:W (P:C)<=L:=Qq v
 let F:(P:C)*(p3 2 X:C)*W P<=24*x*L^(-A):=by
  calc
   _<=(4*x^(1/2:C)*L^(-A-10))*(6*L)*L:=by gcongr
   _=24*x^(1/2:C)*L^(-A-8):=by rw[show -A-8=(-A-10)+1+1 by ring,ep y,ep y,ew];ring
   _<=_:=by
    let a:x^(1/2:C)<=x:=by
     simpa[ew] using(Q4 c (by norm_num:(1/2:C)<=1))
    apply kv (kw a (by norm_num:(0:C)<=24)) (Q4 z (by linarith)) (by positivity) (by positivity)
 let V:=WM X T k r n Q hk h;apply V.trans
 change((∑d∈bi 1 R,Qc x d/((fK d):C))+(n:C)*QM P X T R k)*(kI P:C)^2+(P:C)*(p3 2 X:C)*W P<=(8*M+192024)*x*L^(-A)
 rw[add_mul];nlinarith[S,m,F]
lemma WO{A M x:C}(H:0<A)(B:0<=M) (r:0<=x)(e:16<=⌊x⌋₊)(F:2<=W (⌊x⌋₊:C)) (w:(W (⌊x⌋₊:C))^(A+10)<=(⌊x⌋₊:C)^(1/32:C)) (S:∀d:o,0<d->(d:C)<=(W (⌊x⌋₊:C))^(A+11)->∀ f:l Z d,(uM f)->
   ‖ZG (⌊x⌋₊:C) f‖<=M*(⌊x⌋₊:C)*(W (⌊x⌋₊:C))^(-2*A-14)):(∑q∈bi 1 ⌊x^(1/2:C)*(W x)^(-(A+10))⌋₊,(Q1 x q:C))<=((8*M+192028)*(2:C)^A)*x*(W x)^(-A):=by
 let X:o:=⌊x⌋₊;let Q:o:=⌊x^(1/2:C)*(W x)^(-(A+10))⌋₊;let L:C:=W (X:C);let T:(16:C)<=X:=by change(16:C)<=(⌊x⌋₊:C);exact_mod_cast e
 let m:(1:C)<=X:=by linarith
 let v:(0:C)<X:=by linarith
 let j:(X:C)<=x:=eL r;let N:x<(X:C)+1:=eQ x;let y:1<=L:=by dsimp[L,X];linarith
 let k:0< L:=by linarith
 let u:L<=W x:=eh v j;let K:0<W x:=k.trans_le u
 let V:W x<=2*L:=calc
   _<=W (X+1:o):=eh (v.trans_le j) (by push_cast;linarith)
   _<=_:=Dc (by omega)
 let a:x^(1/2:C)<=2*(X:C)^(1/2:C):=by
  rw[<-h4,<-h4]
  calc
   _<=G (4*(X:C)):=YE (by linarith)
   _=_:=by rw[Fn (by norm_num:(0:C)<=4)];norm_num
 let t:(Q:C)<=2*(X:C)^(1/2:C)*L^(-A-10):=by
  calc
   _<=x^(1/2:C)*(W x)^(-(A+10)):=eL (by positivity)
   _<=(2*(X:C)^(1/2:C))*L^(-(A+10)):=kv a (es k u (by linarith)) (by positivity) (by positivity)
   _=_:=by congr 1;congr 1;ring
 let g:L^(-A-10)<=1:=by
  simpa[Fk] using Q4 y (show -A-10<=0 by linarith)
 let R:Q<=X:=by
  let p:2*(X:C)^(1/2:C)<=X:=by
   rw[<-h4];let D:G (X:C)<=(X:C)/2:=by apply(Ff (by positivity)).mpr;nlinarith
   linarith
  let s:2*(X:C)^(1/2:C)*L^(-A-10)<=2*(X:C)^(1/2:C):=by
   simpa[q0] using kw g (by positivity:0<=2*(X:C)^(1/2:C))
  let z:(Q:C)<=X:=t.trans (s.trans p);exact_mod_cast z
 let n:=WN H B e F w t S;let U:(kI Q:C)<=2*L:=Jj R y
 let i:L^2<=(X:C)*L^(-A):=by
  convert EU (c:=2) m y w (show A+2<=A+10 by linarith) (show(1/32:C)<=1 by norm_num) using 1 <;> norm_num
 let b:(∑q∈bi 1 Q,(Q1 x q:C))<=(8*M+192028)*(X:C)*L^(-A):=by
  let z:=TC r Q;let h:(kI Q:C)^2<=4*L^2:=by nlinarith[B7 Q]
  nlinarith[n,z,i,h]
 let E:L^(-A)<=(2:C)^A*(W x)^(-A):=by
  calc
   _<=(W x/2)^(-A):=es (by linarith) (by linarith) (by linarith)
   _=_:=by
    rw[Ś (by linarith:0<=W x) (by norm_num:(0:C)<=2),eu (by norm_num:(0:C)<=2),div_inv_eq_mul]
    ring
 apply b.trans
 calc
  _<=(8*M+192028)*x*((2:C)^A*(W x)^(-A)):=by gcongr
  _=_:=by ring
lemma W6(b:FF):Fv:=by
 intro A t;obtain⟨M,r,x₀,p,k⟩:=b (2*A+14) (A+11) (by linarith) (by linarith)
 refine⟨A+10,by linarith,(8*M+192028)*(2:C)^A,by positivity,?_⟩;let y:Tendsto (λx:C=>(⌊x⌋₊:C)) bg bg:=tendsto_natCast_atTop_atTop.comp uG
 let g:∀ᶠ x:C in bg,(∑q∈bi 1 ⌊x^(1/2:C)*(W x)^(-(A+10))⌋₊,(Q1 x q:C))<=((8*M+192028)*(2:C)^A)*x*(W x)^(-A):=by
  filter_upwards[bh (0:C),uG.eventually (bh (16:o)),(h5.comp y).eventually_ge_atTop 2,y.eventually_ge_atTop x₀,y.eventually (J9 (A+10) (by norm_num:(0:C)<1/32))]
   with x u c e w h
  apply WO t r.le u c e h;intro d f j a v;convert k (⌊x⌋₊:C) w d f j a v using 1;congr 1;congr 1;ring
 obtain⟨z,s⟩:=zc.mp g;refine⟨kp z 2,by linarith[kj z (2:C)],?_⟩;intro x u;exact s x ((ki z (2:C)).trans u)
def Zx{q:o}[hP q](x:l Z q):Z->Z:=if x=1 then ws q else (uR x)
def Az{q:o}[hP q](x:l Z q)(s:Z):Z:= -deriv (Zx x) s/Zx x s
lemma EM{q:o}[hP q](y:l Z q):Fw Z (Zx y):=by
 unfold Zx
 split_ifs with x
 ·exact uN q
 ·exact wr x
lemma EN{q:o}[hP q](u:l Z q){s:Z}(z:1<=s.re):Zx u s≠0:=by
 unfold Zx
 split_ifs with y
 ·rcases eq_or_ne s 1 with rfl | x
  ·exact l.LFunctionTrivChar₁_apply_one_ne_zero q
  ·rw[ws,BA x]
   refine Aw (uB.mpr x) ?_;exact wz 1 (.inr x) z
 ·exact wz u (.inl y) z
lemma Hl{q:o}[hP q](x:l Z q){s:Z}(y:Zx x s≠0):QV Z (Az x) s:=by
 let h:=(EM x).analyticAt s;exact h.deriv.neg.div h y
lemma Hm{q:o}[hP q](x:l Z q){s:Z}(y:1< s.re):Az x s =Zk (λn:o=>x (n:Y q)*(b6 n:Z)) s -(if x=1 then 1/(s-1) else 0):=by
 let z:s≠1:=by intro h;simp[h] at y
 let v:=l.LSeries_twist_vonMangoldt_eq x y
 change Zk (λn:o=>x (n:Y q)*(b6 n:Z)) s= -deriv (Zk (λn:o=>x (n:Y q))) s /Zk (λn:o=>x (n:Y q)) s at v
 rw[v,<-uT x y,<-l.deriv_LFunction_eq_deriv_LSeries x y]
 by_cases u:x=1
 ·subst x
  let w:=wz (1:l Z q) (.inr z) y.le
  simp[Az,Zx,↓reduceIte];rw[l.deriv_LFunctionTrivChar₁_apply_of_ne_one q z,ws,BA z]
  change -((s-1)*deriv (uR (1:l Z q)) s +uR (1:l Z q) s) /((s-1)*uR (1:l Z q) s)=_
  field_simp;ring
 ·simp[Az,Zx,u]
-- DirichletGrowth
section
open Complex Filter Topology Set MeasureTheory Asymptotics
def QG(A:C->Z)(u:C)(s:Z):Z:=∫t in Ioi u,A t*(t:Z)^(-(s+1))
lemma DX{A:C->Z}{u D:C}(y:0<u)(w:0<=D) (v:BQ A)(z:∀t,u<t->‖A t‖<=D){s:Z}(r:0< s.re):IntegrableOn (λt=>A t*(t:Z)^(-(s+1))) (Ioi u):=by
 let x:(-(s+1)).re< -1:=by simp[neg_re,add_re,one_re];linarith
 let j:=(integrableOn_Ioi_norm_cpow_of_lt x y).const_mul D
 let k:=(GB x y).aestronglyMeasurable;refine j.mono (v.aestronglyMeasurable.restrict.mul k) ?_
 filter_upwards[dt kr] with t e
 rw[qT,en,j1 (kz w (qa _))];exact kx (z t e) (qa _)
lemma J1{A:C->Z}{u D:C}(x:0<u)(_hD:0<=D) (_hA:BQ A)(z:∀t,u<t->‖A t‖<=D){s:Z}(j:0< s.re):‖QG A u s‖<=D*u^(-s.re)/s.re:=by
 let w:=(integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) x).const_mul D
 calc
  _<=∫t in Ioi u,D*t^(-s.re-1):=by
   apply norm_integral_le_of_norm_le w
   filter_upwards[dt kr] with t y
   rw[qT,norm_cpow_eq_rpow_re_of_pos (x.trans y)];simp[neg_re,add_re,one_re,neg_add_rev];let v:-1+ -s.re= -s.re-1:=by ring
   rw[v];exact kx (z t y) (ev (x.trans y).le _)
  _=_:=by rw[dv,integral_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) x];ring_nf
lemma WA{A:C->Z}{u:C}(z:0<=u)(s:Z):QG A u s=Av ((Ioi u).indicator A) (-s):=by
 rw[Av];simp_rw[<-hW.indicator_smul]
 rw[integral_indicator kr,Measure.restrict_restrict kr];let y:Ioi u ∩ Ioi 0=Ioi u:=hW.inter_eq_left.mpr (λt x=>z.trans_lt x)
 rw[y];unfold QG;apply dx kr;intro t x;simp[u2];rw[kt];congr 2;ring
lemma Wz{A:C->Z}{u D:C}(v:0<u)(c:0<=D) (r:BQ A)(k:∀t,u<t->‖A t‖<=D){s:Z}(h:0< s.re):AW Z (QG A u) s:=by
 let B:=(Ioi u).indicator A;let g:BQ B:=r.indicator kr
 let y:∀t,‖B t‖<=D:=by
  intro t;by_cases x:u<t
  ·simpa[B,x] using k t x
  ·simpa[B,x] using c
 let j:LocallyIntegrableOn B (Ioi 0):=((locallyIntegrable_const D).mono g.aestronglyMeasurable (.of_forall (λt=>(y t).trans (kg D)))).locallyIntegrableOn _
 let w:B=O[bg] (λt:C=>t^(-(0:C))):=by refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩;intro t;simpa using y t
 let e:B=O[𝓝[>] 0] (λt:C=>t^(-(-s.re-1))):=by
  refine isBigO_iff.mpr ⟨0,?_⟩
  filter_upwards[GY (gt_mem_nhds v)] with t x
  simp[B,Dg.mpr x.le]
 let d:=mellin_differentiableAt_of_isBigO_rpow j w (by simpa using h:(-s).re<0) e (by simp:-s.re-1<(-s).re)
 let f:QG A u=λz=>Av B (-z):=funext (WA v.le);rw[f];exact d.comp s J0.neg
open Finset
lemma H6{f:o->Z}{q:o}(y:0<q) (v:∀n,f (q+n)=f n)(w:∑n∈range q,f n=0)(z:∀n,‖f n‖<=1)(N:o):‖∑n∈range N,f n‖<=q:=by
 induction N using KN with
 | h N ih=>
  by_cases x:N<q
  ·calc
    _<=∑n∈range N,‖f n‖:=qi _ _
    _<=∑_n∈range N,(1:C):=df (λn _=>z n)
    _=N:=by simp
    _<=q:=mod_cast x.le
  ·let u:q+(N-q)=N:=e7 (Dg.mp x)
   rw[<-u,sum_range_add,w,uJ];simp_rw[v];exact ih _ (Uy (km y (Dg.mp x)) y)
lemma FU{q:o}[hP q]{x:l Z q}(y:x≠1):∑n∈range q,x (n:Y q)=0:=by
 rw[<-w2];let u:=(ľ q).toEquiv.sum_comp x;cases q with
 | zero=>exact(f0 0 rfl).elim
 | succ q=>
  let z:=u.trans (XI.sum_eq_zero_of_ne_one y);change(∑i:J (q+1),x i)=0 at z
  calc
   _=∑i:J (q+1),x (i:J (q+1)):=by apply dU rfl;intro i v;congr 1;exact J.cast_val_eq_self i
   _=0:=z
lemma Wd{q:o}[hP q]{x:l Z q}(y:x≠1)(N:o):‖∑n∈Icc 1 N,x (n:Y q)‖<=q+1:=by
 let z:=H6 (nz q) (f:=λn=>x (n:Y q)) (by intro n;simp) (FU y) (λn=>x.norm_le_one _) (N+1)
 let u:∑n∈range (N+1),x (n:Y q) =x (0:Y q)+∑n∈Icc 1 N,x (n:Y q):=by
  rw[KG,<-F3 (Yf N)];simp
 rw[u] at z
 calc
  _=‖(x (0:Y q)+∑n∈Icc 1 N,x (n:Y q))-x 0‖:=by congr 1;ring
  _<=‖x (0:Y q)+∑n∈Icc 1 N,x (n:Y q)‖+‖x 0‖:=qf _ _
  _<=q+1:=jJ z (x.norm_le_one _)
def Zr(f:o->Z)(c:Z)(t:C):Z:=(∑n∈Icc 1 ⌊t⌋₊,f n)-c*t
lemma Au(f:o->Z)(c:Z):BQ (Zr f c):=by
 exact((measurable_of_countable (λN:o=>∑n∈Icc 1 N,f n)).comp
  Nat.measurable_floor).sub (measurable_const.mul bB.measurable)
def Qg(f:o->Z)(c:Z)(s:Z):Z:=c+s*QG (Zr f c) 1 s
lemma EQ{f:o->Z}{c:Z}{D:C}(x:0<=D) (y:∀t,1<t->‖Zr f c t‖<=D){s:Z}(z:0< s.re):AW Z (Qg f c) s:=by
 exact(differentiableAt_const c).add (J0.mul (Wz uK x (Au f c) y z))
lemma ER{f:o->Z}{c:Z}{D:C} (g:∀n,‖f n‖<=1)(e:0<=D) (d:∀t,1<t->‖Zr f c t‖<=D){s:Z}(y:1< s.re):Qg f c s=Zk f s-c/(s-1):=by
 have r:(λn=>∑k∈Icc 1 n,‖f k‖)=O[bg] (λn=>(n:C)^(1:C)):=by
  refine isBigO_iff.mpr ⟨1,.of_forall (λn=>?_)⟩;simp only[ew,qn,en];rw[j1 (sum_nonneg (λ_ _=>qa _))]
  calc
   _<=∑_k∈Icc 1 n,(1:C):=df (λn _=>g n)
   _<=|(n:C)|:=by simp
 rw[LSeries_eq_mul_integral' f QT y r]
 have u:=DX uK e (Au f c) d (uK.trans y)
 have b:=GB (by simpa using neg_lt_neg y:(-s).re< -1) uK
 have z (t:C) (q:1<t):(∑k∈Icc 1 ⌊t⌋₊,f k)*(t:Z)^(-(s+1)) =Zr f c t*(t:Z)^(-(s+1))+c*(t:Z)^(-s):=by
  have j:(t:Z)≠0:=by exact_mod_cast(uK.trans q).ne'
  have v:(t:Z)*(t:Z)^(-(s+1))=(t:Z)^(-s):=by
   nth_rw 1 [<-Fd (t:Z)]
   rw[<-Fe _ _ j];congr 1;ring
  dsimp[Zr];rw[EW,ks c,v];ring
 have w:s-1≠0:=by intro h;have:=jk bc h;simp at this;linarith
 have a:∫t in Ioi (1:C),(t:Z)^(-s)=1/(s-1):=by
  rw[integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg y:(-s).re< -1) uK];simp only[ofReal_one,one_cpow];have z:-s+1= -(s-1):=by ring
  rw[z,neg_div_neg_eq]
 rw[dx kr z,integral_add u (b.const_mul c),dv,a]
 dsimp[Qg,QG];field_simp[w];ring
lemma Kj{f:o->Z}(x:f 0=0)(N:o):∑k∈Icc 0 N,f k=∑k∈Icc 1 N,f k:=by
 rw[<-F3 (Yf N)];simp[x]
lemma Mf{f:o->Z}(w:f 0=0){N:o}(v:1<=N){s:Z}(g:0< s.re):∑n∈Icc 1 N,f n*(n:Z)^(-s) =(∑n∈Icc 1 N,f n)*(N:Z)^(-s) +s*∫t in (1:C)..N,(∑n∈Icc 1 ⌊t⌋₊,f n)*(t:Z)^(-(s+1)):=by
 let j:(1:C)<=N:=mod_cast v
 let r:s≠0:=ċ g
 have u (t:C) (x:t∈pv 1 (N:C)):HasDerivAt (λt:C=>(t:Z)^(-s)) ((-s)*(t:Z)^(-(s+1))) t:=by
  rw[show -(s+1)= -s-1 by ring];exact hasDerivAt_ofReal_cpow_const ((uK.trans_le x.1).ne') (neg_ne_zero.mpr r)
 let e:UB (λt:C=>(-s)*(t:Z)^(-(s+1))) (pv 1 (N:C)):=by
  intro t x
  exact(Ws.mul (ę _ _ (.inr (uK.trans_le x.1).ne'))).continuousWithinAt
 let d:IntegrableOn (deriv (λt:C=>(t:Z)^(-s))) (pv 1 (N:C)):=e.integrableOn_Icc.congr_fun (λt x=>(u t x).deriv.symm) measurableSet_Icc
 let z:=sum_mul_eq_sub_sub_integral_mul' f v (λt x=>(u t (by simpa using x)).differentiableAt) (by simpa using d)
 let c:(insert 1 (bk 1 N):Zo o)=bi 1 N:=by ext k;simp[d2,bx,bu];omega
 let y:(∫t in hW.Ioc (1:C) (N:C),deriv (λt:C=>(t:Z)^(-s)) t*∑k∈Icc 0 ⌊t⌋₊,f k) =(-s)*∫t in (1:C)..N,(∑k∈Icc 1 ⌊t⌋₊,f k)*(t:Z)^(-(s+1)):=by
  rw[kb.integral_of_le j,<-dv]
  apply dx measurableSet_Ioc;intro t x;dsimp only;rw[(u t ⟨x.1.le,x.2⟩).deriv,Kj w];ring
 simp[eF,bS,bV] at z;rw[y] at z;simp[one_cpow,qn,Kj w,ĵ,sum_singleton] at z
 conv_lhs=>rw[<-c,sum_insert (by simp)]
 simp[eF,one_cpow,q0];simp_rw[kt (f _) ((_:Z)^(-s))];rw[z];ring
lemma Wv{N:C}(x:1<=N)(s:Z):(N:Z)^(1-s)-1=(1-s)*∫t in (1:C)..N,(t:Z)^(-s):=by
 by_cases u:s=1
 ·subst s
  simp
 ·let z:(0:C)∉UA 1 N:=by rw[DA x];simp
  rw[integral_cpow (.inr ⟨by simpa using u,z⟩)];simp[bV,one_cpow];let y:-s+1=1-s:=by ring
  rw[y];field_simp
lemma T2{f:o->Z}{c:Z}{D:C}(p:f 0=0) (q:0<=D)(a:∀t,1<t->‖Zr f c t‖<=D){N:o}(u:1<=N){s:Z}(r:0< s.re):Qg f c s=(∑n∈Icc 1 N,f n*(n:Z)^(-s)) -Zr f c N*(N:Z)^(-s) +s*QG (Zr f c) N s -
  c*∫t in (1:C)..N,(t:Z)^(-s):=by
 let x:(1:C)<=N:=mod_cast u
 let b:(N:Z)≠0:=mod_cast(km pR u).ne'
 let e:=DX uK q (Au f c) a r;let g:=kb.integral_Ioi_sub_Ioi e x
 let m:∀t∈pv (1:C) (N:C),(t:Z)*(t:Z)^(-(s+1))=(t:Z)^(-s):=by
  intro t z;let h:(t:Z)≠0:=mod_cast(uK.trans_le z.1).ne'
  nth_rw 1 [<-Fd (t:Z)]
  rw[<-Fe _ _ h];congr 1;ring
 let w:UC (λt:C=>(t:Z)^(-s)) volume 1 N:=kb.intervalIntegrable_cpow (.inr (by rw[DA x];simp))
 let v:UC (λt:C=>Zr f c t*(t:Z)^(-(s+1))) volume 1 N:=(intervalIntegrable_iff_integrableOn_Ioc_of_le x).mpr (e.mono_set hW.Ioc_subset_Ioi_self)
 let y:(∫t in (1:C)..N,(∑n∈Icc 1 ⌊t⌋₊,f n)*(t:Z)^(-(s+1))) =(∫t in (1:C)..N,Zr f c t*(t:Z)^(-(s+1))) +c*∫t in (1:C)..N,(t:Z)^(-s):=by
  rw[<-kb.integral_const_mul,<-kb.integral_add v (w.const_mul c)];apply kb.integral_congr;intro t z;rw[DA x] at z;dsimp[Zr];rw[EW,ks c,m t z];ring
 let j:=Mf p u r;rw[y,<-g] at j
 let d:(N:Z)*(N:Z)^(-s)=(N:Z)^(1-s):=by
  nth_rw 1 [<-Fd (N:Z)]
  rw[<-Fe _ _ b];congr 1
 let k:=Wv x s;simp[bS] at k;dsimp[Qg,QG];rw[j];simp[Zr,eM,bS];rw[EW,ks c,d,sub_eq_iff_eq_add.mp k];ring
lemma Ty{f:o->Z}(k:∀n,‖f n‖<=1){x:C}(t:0<x){s:Z}(e:1-x<=s.re){N:o}(_hN:1<=N):‖∑n∈Icc 1 N,f n*(n:Z)^(-s)‖<=(∑' n:o,(n:C)^(-1-x))*(N:C)^(2*x):=by
 let v:hf (λn:o=>(n:C)^(-1-x)):=ň.mpr (by linarith)
 calc
  _<=∑n∈Icc 1 N,‖f n*(n:Z)^(-s)‖:=qi _ _
  _<=∑n∈Icc 1 N,(n:C)^(-1-x)*(N:C)^(2*x):=by
   apply df;intro n u;let z:(1:C)<=n:=mod_cast(mem_Icc.mp u).1
   let j:(n:C)<=N:=mod_cast(mem_Icc.mp u).2
   let y:=uK.trans_le z;rw[qT];let w:(n:Z)=((n:C):Z):=by simp
   rw[w,AF y,bJ]
   calc
    _<=(n:C)^(-s.re):=by simpa using kx (k n) (ev y.le (-s.re))
    _<=(n:C)^(-1+x):=Q4 z (by linarith)
    _=(n:C)^(-1-x)*(n:C)^(2*x):=by rw[<-ep y];congr 1;ring
    _<=_:=kw (YG y.le j (by positivity)) (ev y.le _)
  _=(∑n∈Icc 1 N,(n:C)^(-1-x))*(N:C)^(2*x):=by rw[sum_mul]
  _<=_:=kx (v.sum_le_tsum _ (λn _=>ev n.cast_nonneg _)) (ev N.cast_nonneg _)
lemma H5{x N:C}(y:0<x)(z:1<=N){s:Z}(j:1-x<=s.re):‖∫t in (1:C)..N,(t:Z)^(-s)‖<=N^x/x:=by
 let w:(0:C)∉UA 1 N:=by rw[DA z];simp
 calc
  _<=∫t in (1:C)..N,t^(-1+x):=by
   apply kb.norm_integral_le_of_norm_le z (.of_forall (λt u=>?_)) (kb.intervalIntegrable_rpow (.inr w))
   rw[AF (uK.trans u.1),bJ];exact Q4 u.1.le (by linarith)
  _=(N^x-1)/x:=by
   rw[integral_rpow (.inl (by linarith:-1< -1+x))];let v:-1+x+1=x:=by ring
   simp[v]
  _<=_:=js (by linarith) y.le
lemma T4{f:o->Z}{c:Z}{D x:C} (h:f 0=0)(S:∀n,‖f n‖<=1)(i:‖c‖<=1)(w:0<=D) (e:∀t,1<=t->‖Zr f c t‖<=D) (y:0<x)(g:x<=1/2){N:o}(k:1<=N){s:Z} (d:1-x<=s.re)(H:D*(1+‖s‖)<=N):
 ‖Qg f c s‖<=((∑' n:o,(n:C)^(-1-x))+2+1/x)*(N:C)^(2*x):=by
 let u:(1:C)<=N:=mod_cast k
 let z:=uK.trans_le u;let j:0< s.re:=by linarith
 let m:1/2<=s.re:=by linarith
 let p:=J1 z w (Au f c) (λt v=>e t (u.trans v.le)) j
 let q:‖Zr f c N*(N:Z)^(-s)‖<=D*(N:C)^(-s.re):=by rw[qT,<-bS N,AF z,bJ];exact kx (e _ u) (ev z.le _)
 let a:‖Zr f c N*(N:Z)^(-s)‖+‖s*QG (Zr f c) N s‖<=2*(N:C)^x:=by
  let v:D*(N:C)^(-s.re)/s.re<=2*D*(N:C)^(-s.re):=by apply(jx j).mpr;let r:=ev z.le (-s.re);nlinarith[kz w r,kz (kz w r) (uC.mpr m)]
  let Q:(N:C)*(N:C)^(-s.re)<=(N:C)^x:=by
   nth_rw 1 [<-ew (N:C)]
   rw[<-ep z];apply Q4 u;linarith
  calc
   _<=D*(N:C)^(-s.re)+‖s‖*(2*D*(N:C)^(-s.re)):=by
    nth_rw 2 [qT]
    exact jJ q (kw (p.trans v) (qa s))
   _<=2*(N:C)*(N:C)^(-s.re):=by
    let b:D+2*‖s‖*D<=2*(N:C):=by nlinarith
    nlinarith[kz (uC.mpr b) (ev z.le (-s.re))]
   _<=_:=by nlinarith[Q]
 let R:‖c*∫t in (1:C)..N,(t:Z)^(-s)‖<=(N:C)^x/x:=by rw[qT];exact(kx i (qa _)).trans (by simpa using H5 y u d)
 let X:(N:C)^x<=(N:C)^(2*x):=Q4 u (by linarith);rw[T2 h w (λt v=>e t v.le) k j]
 calc
  _<=‖∑n∈Icc 1 N,f n*(n:Z)^(-s)‖ +(‖Zr f c N*(N:Z)^(-s)‖+‖s*QG (Zr f c) N s‖)+‖c*∫t in (1:C)..N,(t:Z)^(-s)‖:=by
   calc
    _<=‖(∑n∈Icc 1 N,f n*(n:Z)^(-s))-Zr f c N*(N:Z)^(-s) +s*QG (Zr f c) N s‖+‖c*∫t in (1:C)..N,(t:Z)^(-s)‖:=qf _ _
    _<=(‖(∑n∈Icc 1 N,f n*(n:Z)^(-s))-Zr f c N*(N:Z)^(-s)‖+‖s*QG (Zr f c) N s‖)+‖c*∫t in (1:C)..N,(t:Z)^(-s)‖:=jJ (qR _ _) kk
    _<=_:=by let A:=qf (∑n∈Icc 1 N,f n*(n:Z)^(-s)) (Zr f c N*(N:Z)^(-s));linarith
  _<=((∑' n:o,(n:C)^(-1-x)))*(N:C)^(2*x) +2*(N:C)^x+(N:C)^x/x:=jJ (jJ (Ty S y d k) a) R
  _<=((∑' n:o,(n:C)^(-1-x)))*(N:C)^(2*x) +2*(N:C)^(2*x)+(N:C)^(2*x)/x:=by linarith[js X y.le]
  _=_:=by ring
lemma Dk{x:C}(z:0<x)(y:x<=1/2):∃K:C,0<K/\∀(f:o->Z) (c:Z) (D:C),f 0=0->(∀n,‖f n‖<=1)->‖c‖<=1->0<=D->(∀t,1<=t->‖Zr f c t‖<=D)->∀s:Z,1-x<=s.re->‖Qg f c s‖<=K*((D+1)*(‖s‖+2))^(2*x):=by
 let K₀:=(∑' n:o,(n:C)^(-1-x))+2+1/x;let e:0<K₀:=by let a:0<=∑' n:o,(n:C)^(-1-x):=tsum_nonneg (λn=>ev n.cast_nonneg _);dsimp[K₀];positivity
 refine⟨K₀*2^(2*x),by positivity,?_⟩;intro f c D w b h r g s q;let B:=(D+1)*(‖s‖+2);let v:1<=B:=by dsimp[B];nlinarith[qa s]
 let N:=⌈B⌉₊;let u:B<=(N:C):=DF B;let d:1<=N:=mod_cast(v.trans u)
 let k:(N:C)<=2*B:=by have:=U6 (uK.trans_le v).le;change(N:C)<B+1 at this;linarith
 let j:=T4 w b h r g z y d q (show D*(1+‖s‖)<=(N:C) from (by dsimp[B] at u;nlinarith[qa s]))
 calc
  _<=K₀*(N:C)^(2*x):=j
  _<=K₀*(2*B)^(2*x):=kw (YG N.cast_nonneg k (by positivity)) e.le
  _=_:=by rw[XG (by norm_num) (by linarith:0<=B)];ring
def Qk(f:o->Z)(n:o):Z:=if n=0 then 0 else f n
lemma Bs(f:o->Z):Qk f 0=0:=by simp[Qk]
lemma Yx{f:o->Z}(x:∀n,‖f n‖<=1)(n:o):‖Qk f n‖<=1:=by
 by_cases y:n=0 <;> simp[Qk,y,x]
lemma EY(f:o->Z)(N:o):∑n∈Icc 1 N,Qk f n=∑n∈Icc 1 N,f n:=by
 apply sum_congr rfl;intro n x;simp[Qk,show n≠0 from Nat.ne_of_gt (mem_Icc.mp x).1]
lemma DJ(f:o->Z)(s:Z):Zk (Qk f) s=Zk f s:=by
 apply FA;intro n x;simp[Qk,x]
lemma Ae{q:o}[hP q]{y:l Z q} (x:y≠1)(t:C):‖Zr (Qk (λn=>y (n:Y q))) 0 t‖<=q+1:=by
 simpa[Zr,EY] using Wd x ⌊t⌋₊
lemma B0{t:C}(y:1<=t):‖Zr (Qk (λ_=>1)) 1 t‖<=1:=by
 simp[Zr,EY,dX,qj,q0,eA,e3,qn]
 rw[<-bS,<-ba,bM,en];let x:=(show(0:C)<=t by linarith);rw[j2 (sub_nonpos.mpr (eL x))];have:=eQ t;linarith
lemma Bu{q:o}[hP q]{x:l Z q} (y:x≠1){s:Z}(u:0< s.re):Qg (Qk (λn=>x (n:Y q))) 0 s=(uR x) s:=by
 let f:=Qk (λn=>x (n:Y q))
 let w:DG Z (Qg f 0) {s:Z | 0< s.re}:=by
  apply n2 ?_ (continuous_re.isOpen_preimage _ EG);intro s u
  exact(EQ (by positivity:(0:C)<=q+1) (λt _=>Ae y t) u).differentiableWithinAt
 let j:DG Z (uR x) {s:Z | 0< s.re}:=λs _=>(wr y).analyticAt s
 let k:Qg f 0=ᶠ[𝓝 (2:Z)] (uR x):=by
  filter_upwards[(continuous_re.tendsto (2:Z)).eventually (Bn (by norm_num:(1:C)<(2:Z).re))] with z v
  rw[ER (Yx (λn=>x.norm_le_one _)) (by positivity:(0:C)<=q+1) (λt _=>Ae y t) v]
  simp[zero_div,uD];rw[DJ,uT x v]
 exact w.eqOn_of_preconnected_of_eventuallyEq j (Wu 0).isPreconnected (show(2:Z)∈{s:Z | 0<s.re} by norm_num) k u
lemma UD{z:C}(v:0<z)(x:z<=1/2):∃K:C,0<K/\∀(q:o) [hP q] (u:l Z q),u≠1->∀s:Z,1-z<=s.re->‖(uR u) s‖<=K*((q+2)*(‖s‖+2))^(2*z):=by
 obtain⟨K,j,h⟩:=Dk v x;refine⟨K,j,λq _ u y s k=>?_⟩
 let w:=h _ 0 (q+1) (Bs _) (Yx (λn=>u.norm_le_one _)) (by simp) (by positivity) (λt _=>Ae y t) s k
 rw[Bu y (by linarith)] at w;convert w using 1;congr 3;ring
lemma K9{x:C}(j:0<x)(u:x<=1/2):∃K:C,0<K/\∀(f:o->Z) (c:Z) (D:C),f 0=0->(∀n,‖f n‖<=1)->‖c‖<=1->0<=D->(∀t,1<=t->‖Zr f c t‖<=D)->∀s:Z,1-x/2<=s.re->‖deriv (Qg f c) s‖<=K*((D+1)*(‖s‖+2))^(2*x):=by
 obtain⟨K,p,h⟩:=Dk j u;refine⟨K*2^(2*x)/(x/2),by positivity,?_⟩;intro f c D b i m r d s R;let y:0<x/2:=by positivity
 have e (z:Z) (v:dist z s<=x/2):1-x<=z.re:=by let w:=bd (s-z);rw[YH,<-jp,dist_comm] at w;linarith
 let w:BN Z (Qg f c) (ud s (x/2)):=by
  apply n1
  rw[DS _ y.ne'];intro z v;exact(EQ r (λt Q=>d t Q.le) (by have:=e z (Metric.mem_closedBall.mp v);linarith)).differentiableWithinAt
 have a (z:Z) (v:z∈zp s (x/2)):‖Qg f c z‖<=K*2^(2*x)*((D+1)*(‖s‖+2))^(2*x):=by
  let k:=Metric.mem_sphere.mp v;let q:=e z k.le
  let S:‖z‖+2<=2*(‖s‖+2):=by
   have:‖z‖<=dist z s+‖s‖:=by simpa[jp] using qR (z-s) s
   rw[k] at this;nlinarith[qa s]
  calc
   _<=K*((D+1)*(‖z‖+2))^(2*x):=h f c D b i m r d z q
   _<=K*(2*((D+1)*(‖s‖+2)))^(2*x):=kw (YG (by positivity) (by nlinarith) (by positivity)) p.le
   _=_:=by rw[XG (by positivity) (by positivity)];ring
 let g:=Kz y w a;convert g using 1;ring
end
-- TaylorBounds
section
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma Hc{a:o->C}{M r z:C}(_hM:0<=M) (k:0< r)(u:0<=z)(t:z< r) (e:∀n,|a n|<=M/r^n)(N:o):
 |∑' n:o,a (n+N)*z^(n+N)|<=M*(z/r)^N/(1-z/r):=by
 let y:0<=z/r:=k2 u k.le;let x:z/r<1:=(J4 k).mpr t;let w:=(TD y x).mul_left (M*(z/r)^N)
 have v (n:o):‖a (n+N)*z^(n+N)‖<=(M*(z/r)^N)*(z/r)^n:=by
  rw[en,ho,j1 (qt u _)]
  calc
   _<=(M/r^(n+N))*z^(n+N):=kx (e _) (qt u _)
   _=M*(z/r)^(n+N):=by rw[kE];ring
   _=_:=by rw[pow_add];ring
 let j:=w.of_nonneg_of_le (λn=>qa _) v
 calc
  _=‖∑' n:o,a (n+N)*z^(n+N)‖:=(en _).symm
  _<=∑' n:o,‖a (n+N)*z^(n+N)‖:=norm_tsum_le_tsum_norm j
  _<=∑' n:o,(M*(z/r)^N)*(z/r)^n:=j.tsum_le_tsum v w
  _=_:=by rw[uH,tsum_geometric_of_lt_one y x];rfl
lemma T8{a:o->C}{R M r z:C}{N:o} (q:0<=M)(t:0< r)(x:1<z)(w:z< r) (j:∀n,|a n|<=M/r^n)(c:1-R<=a 0) (p:∀n,-R<=a n)(A:1<=N) (S:(∑' n:o,a n*z^n)<=R/(z-1)) (h:M*(z/r)^N/(1-z/r)<=1/2):(z-1)/2<=R*z^N:=by
 let f:∀n,(if n=0 then 1 else (0:C))-R*z^n<=a n*z^n:=by
  intro n;by_cases k:n=0
  ·simpa[k] using c
  ·simp[k,↓reduceIte,Kt]
   nlinarith[kx (p n) (qt (uK.trans x).le n)]
 let b:=df (s:=range N) (λn _=>f n);let e:(∑n∈range N,if n=0 then 1 else (0:C))=1:=by simp[show 0<N by omega]
 rw[dk,e,<-mul_sum] at b
 let d:=Hc q t (uK.trans x).le w j N;let H:-(1/2:C)<=∑' n:o,a (n+N)*z^(n+N):=by have:=(hm.mp (d.trans h)).1;linarith
 let i:hf (λn:o=>a n*z^n):=by
  let v:0<=z/r:=by positivity
  let y:z/r<1:=(J4 t).mpr w;apply((TD v y).mul_left M).of_norm_bounded;intro n;rw[en,ho,j1 (qt (uK.trans x).le _)]
  calc
   _<=(M/r^n)*z^n:=kx (j _) (qt (uK.trans x).le _)
   _=M*(z/r)^n:=by rw[k1,kE];ring
 let X:=i.sum_add_tsum_nat_add N;let m:1/2<=R/(z-1)+R*(∑n∈range N,z^n):=by linarith
 let g:=WX z N
 let Q:=(kh (sub_pos.mpr x)).mp (show(1/2:C)<=(R+R*(∑n∈range N,z^n)*(z-1))/(z-1) from by rw[add_div,mul_div_cancel_right₀ _ (sub_pos.mpr x).ne'];exact m)
 let u:R+R*(∑n∈range N,z^n)*(z-1)=R*z^N:=by rw[ks R,g];ring
 rw[u] at Q;linarith
def QA(H:Z->Z)(n:o):C:=(((-1:Z)^n)*((fL n):Z)⁻¹*ZM n H 2).re
lemma Tk{H:Z->Z}{r z:C} (w:Xp Z H (ud 2 r))(j:|z| < r):HasSum (λn=>QA H n*z^n) (H ((2-z:C):Z)).re:=by
 let v:((2-z:C):Z)∈ud (2:Z) r:=by
  rw[Metric.mem_ball,jp];let x:((2-z:C):Z)-(2:Z)= -(z:Z):=by push_cast;ring
  simpa[x,bM,en] using j
 let y:=(ď w v).map MD bE
 change HasSum (λn=>(((fL n):Z)⁻¹ *((((2-z:C):Z)-2)^n*ZM n H 2)).re) (H ((2-z:C):Z)).re at y
 convert y using 1;funext n;dsimp[QA];let x:((2-z:C):Z)-(2:Z)= -(z:Z):=by push_cast;ring
 rw[x,show(-(z:Z))^n=(-1:Z)^n*(z:Z)^n by rw[<-q3];congr 1;ring]
 let u:((fL n):Z)⁻¹*((-1:Z)^n*(z:Z)^n*ZM n H 2) =((-1:Z)^n*((fL n):Z)⁻¹*ZM n H 2)*(z:Z)^n:=by ring
 rw[u];simp[<-bW,bI,bX,bP,qD,uD]
lemma Tl{H:Z->Z}{r M:C}(z:0< r) (y:BN Z H (ud 2 r)) (x:∀s∈zp 2 r,‖H s‖<=M)(n:o):
 |QA H n|<=M/r^n:=by
 let u:=Ky n z y x;let v:((fL n):C)≠0:=by positivity
 calc
  _<=‖(-1:Z)^n*((fL n):Z)⁻¹*ZM n H 2‖:=Ĝ _
  _=((fL n):C)⁻¹*‖ZM n H 2‖:=by simp[qe]
  _<=((fL n):C)⁻¹*(((fL n):C)*M/r^n):=by gcongr
  _=_:=by field_simp
lemma Tm(R:C)(n:o):QA (λs:Z=>(R:Z)/(s-1)) n=R:=by
 unfold QA;simp only[jq,iteratedDeriv_const_mul_field]
 have z:ZM n (λs:Z=>(s-1)⁻¹) 2=(-1:Z)^n*(fL n):=by
  rw[iteratedDeriv_eq_iterate]
  simpa only[qn,qp,show(2:Z)-1=1 by norm_num,one_zpow,q0] using
   jl (iter_deriv_inv_linear_sub n (1:Z) 1) 2
 rw[z];have y:((fL n):Z)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have u:(-1:Z)^n*(-1:Z)^n=1:=by rw[<-q3];simp
 have x:(-1:Z)^n*((fL n):Z)⁻¹*((R:Z)*((-1:Z)^n*(fL n)))=R:=by
  calc
   _=((-1:Z)^n*(-1:Z)^n)*(R:Z)*(((fL n):Z)⁻¹*(fL n)):=by ring
   _=_:=by rw[u,inv_mul_cancel₀ y];ring
 rw[x,bX]
lemma To{F x:Z->Z}(z:QV Z F 2) (u:QV Z x 2)(n:o):QA (λs=>F s-x s) n=QA F n-QA x n:=by
 unfold QA;let y:=iteratedDeriv_sub (n:=n) z.contDiffAt u.contDiffAt;change ZM n (λs=>F s-x s) 2=_ at y;rw[y,q4,YH]
open scoped ComplexOrder in
lemma Tj{a:o->Z}(x:∀n,0<=a n) (y:ux a<(2:C))(n:o):0<=QA (Zk a) n:=by
 let h:=Zk.iteratedDeriv_alternating x y n;let u:(0:C)<=((fL n):C)⁻¹:=by positivity
 let v:=(Ċ.mp h).1;unfold QA
 let z:(-1:Z)^n*((fL n):Z)⁻¹*ZM n (Zk a) 2 =((fL n):Z)⁻¹*((-1:Z)^n*ZM n (Zk a) 2):=by ring
 rw[z];simpa using kz u v
open scoped ComplexOrder in
lemma UK{a:o->Z}(u:∀n,0<=a n) (y:1<=a 1)(v:ux a<(2:C)):1<=(Zk a 2).re:=by
 let w:Yg a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using v)
 let x:=w.le_tsum 1 (λn _=>Zk.term_nonneg (u n) 2);let z:uy a 2 1=a 1:=by simp
 rw[z] at x;exact(č.mp (y.trans x)).1
open scoped ComplexOrder in
lemma Tn{H:Z->Z}{a:o->Z}{R:C} (y:∀n,0<=a n)(u:1<=a 1) (x:ux a<(2:C)) (z:H=ᶠ[𝓝 (2:Z)] λs=>Zk a s-(R:Z)/(s-1)):1-R<=(H 2).re/\∀n,-R<=QA H n:=by
 let v:QV Z (Zk a) 2:=LSeries_analyticOnNhd a 2 (by simpa using x);let w:QV Z (λs:Z=>(R:Z)/(s-1)) 2:=DM.div (BS.sub DM) (by norm_num)
 constructor
 ·rw[z.self_of_nhds]
  let h:=UK y u x;simp[show(2:Z)-1=1 by norm_num,div_one,YH,bX];linarith
 ·intro n
  unfold QA;rw[z.iteratedDeriv_eq];change -R<=QA (λs=>Zk a s-(R:Z)/(s-1)) n;rw[To v w,Tm];linarith[Tj y x n]
lemma T9{a:o->C}{R A Q z y:C} (H:0<=A)(hQ:2<=Q)(M:12*A<=Q) (k:1<z)(D:z<=5/4)(t:60*(z-1)<=y) (E:∀n,|a n|<=(A*Q^4)/(3/2)^n) (e:1-R<=a 0)(V:∀n,-R<=a n) (K:(∑' n:o,a n*z^n)<=R/(z-1)):
 ((z-1)/(2*z))*Q^(-y)<=R:=by
 let u:0<Q:=by linarith
 let r:1<=Q:=by linarith
 let f:0<W Q:=ek (by linarith);let w:0<z:=by linarith
 let g:0<W z:=ek k;let N:o:=⌈60*W Q⌉₊;let S:60*W Q<=(N:C):=DF _;let i:(N:C)<60*W Q+1:=U6 (by positivity)
 let F:1<=N:=by have:0<(N:C):=km (by positivity) S;exact_mod_cast(show 1<=N from F8.mpr (mod_cast this.ne'))
 let j:0<=z/(3/2):=by positivity
 let v:z/(3/2)<=5/6:=by linarith
 let x:W (5/6:C)<=-(1/6:C):=by have:=ei (by norm_num:(0:C)<5/6);linarith
 let m:(z/(3/2))^N<=Q^(-10:C):=by
  calc
   _<=(5/6:C)^N:=qq j v N
   _=eY (W (5/6:C)*(N:C)):=by rw[<-et,er (by norm_num:(0:C)<5/6)]
   _<=eY (W Q*(-10)):=by apply ed.mpr;let p:(0:C)<=N:=eC N;nlinarith[kx x p]
   _=_:=(er u _).symm
 let X:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))<=1/2:=by
  let s:0<1-z/(3/2):=by linarith
  let q:Q^4*Q^(-10:C)<=Q⁻¹:=by
   calc
    _=Q^(-6:C):=by rw[<-et,<-ep u];norm_num
    _<=Q^(-1:C):=Q4 r (by norm_num)
    _=Q⁻¹:=ŉ Q
  let hp:(A*Q^4)*(z/(3/2))^N<=A/Q:=by
   calc
    _<=(A*Q^4)*Q^(-10:C):=kw m (by positivity)
    _<=A*Q⁻¹:=by rw[ks];exact kw q H
    _=_:=by rw[jq]
  let U:A/Q<=1/12:=(jx u).mpr (by linarith);apply(jx s).mpr;nlinarith
 let d:=T8 (by positivity:(0:C)<=A*Q^4) (by norm_num:(0:C)<3/2) k (by linarith:z<3/2) E e V F K X
 let c:z^N<=z*Q^y:=by
  let b:60*W z<=y:=by have:=ei w;linarith
  calc
   _=eY (W z*(N:C)):=by rw[<-et,er w]
   _<=eY (W z+(W Q)*y):=by apply ed.mpr;let P:=kw i.le g.le;let h2:=kw b f.le;nlinarith
   _=_:=by rw[eZ,ee w,er u]
 let B:0<=R:=by by_contra! h;have:=mul_neg_of_neg_of_pos h (qx w N);linarith
 let T:(z-1)/2<=R*(z*Q^y):=d.trans (kw c B);rw[eu u.le,<-jq];apply(jx (ez u y)).mpr;apply(jx (by positivity:(0:C)<2*z)).mpr;nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def Q0:Z->Z:=Qg (Qk (λ_=>1)) 1
lemma Do{s:Z}(x:0< s.re):AW Z Q0 s:=EQ QT (λ_ y=>B0 y.le) x
lemma Mh{s:Z}(x:1< s.re):Q0 s=u1 s-1/(s-1):=by
 rw[Q0,ER (Yx (by simp))
  QT (λ_ y=>B0 y.le) x,DJ]
 rw[show(λ_:o=>(1:Z))=1 from rfl,UJ x]
lemma JX{s:Z}(j:0< s.re):ws 1 s=(s-1)*Q0 s+1:=by
 let u:DG Z (ws 1) {s:Z | 0< s.re}:=λz _=>(uN 1).analyticAt z
 let v:DG Z (λs:Z=>(s-1)*Q0 s+1) {s:Z | 0< s.re}:=by apply n2 ?_ (continuous_re.isOpen_preimage _ EG);intro z x;exact(((J0.sub_const 1).mul (Do x)).add_const 1).differentiableWithinAt
 let w:ws 1=ᶠ[𝓝 (2:Z)]
  λs:Z=>(s-1)*Q0 s+1:=by
  filter_upwards[(continuous_re.tendsto (2:Z)).eventually (Bn (by norm_num:(1:C)<(2:Z).re))] with z x
  let y:z≠1:=by intro h;simp[h] at x
  rw[ws,BA y,wx,wv,Mh x]
  field_simp;ring
 exact u.eqOn_of_preconnected_of_eventuallyEq v (Wu 0).isPreconnected (show(2:Z)∈{s:Z | 0< s.re} by norm_num) w j
lemma F0{s:Z}(z:0< s.re)(x:s≠1):Q0 s=u1 s-1/(s-1):=by
 let h:=JX z;rw[ws,BA x,wx,wv] at h
 let y:s-1≠0:=uB.mpr x;apply(mul_left_cancel₀ y);rw[q4,mul_div_cancel₀ _ y]
 linear_combination -h
lemma Ka{f:o->Z}{c:Z}{D:C}(x:0<=D) (y:∀t,1<t->‖Zr f c t‖<=D){s:Z}(z:0< s.re):‖Qg f c s‖<=‖c‖+‖s‖*D/s.re:=by
 let h:=J1 uK x (Au f c) y z;simp[Ō,q0] at h
 calc
  _<=‖c‖+‖s*QG (Zr f c) 1 s‖:=qR _ _
  _<=‖c‖+‖s‖*(D/s.re):=by rw[qT];gcongr
  _=_:=by ring
lemma DR{s:Z}(z:s∈zo 2 (7/4:C)):(1/4:C)<=s.re/\‖s‖<=4:=by
 let u:=Metric.mem_closedBall.mp z;let x:=bd ((2:Z)-s);rw[YH,<-jp,dist_comm] at x;let y:‖s‖<=dist s 2+‖(2:Z)‖:=by simpa[jp] using qR (s-2) (2:Z)
 norm_num at x y;constructor <;> linarith
lemma Kv{s:Z}(y:s∈zo 2 (7/4:C)):‖Q0 s‖<=17:=by
 obtain⟨u,v⟩:=DR y;let x:0< s.re:=by linarith
 let h:=Ka QT (λ_ z=>B0 z.le) x;change ‖Q0 s‖<=_ at h;norm_num at h;let w:‖s‖/s.re<=16:=(jx x).mpr (by linarith);linarith
lemma BO{q:o}[hP q]{u:l Z q} (x:u≠1){s:Z}(v:s∈zo 2 (7/4:C)):‖(uR u) s‖<=16*((q:C)+1):=by
 obtain⟨w,j⟩:=DR v;let z:0< s.re:=by linarith
 let y:=Ka (by positivity:(0:C)<=q+1) (λt _=>Ae x t) z
 rw[Bu x z] at y;simp[norm_zero,uJ] at y;apply y.trans;apply(jx z).mpr;nlinarith[eC (α:=C) q]
def Yy(P:Z->Z)(s:Z):Z:=Q0 s*P s+dslope P 1 s
lemma T6{P:Z->Z} (y:Xp Z P {s:Z | 0< s.re}):Xp Z (Yy P) {s:Z | 0< s.re}:=by
 let x:{s:Z | 0< s.re}∈𝓝 (1:Z):=(continuous_re.isOpen_preimage _ EG).mem_nhds (by norm_num)
 let z:=(Ė x).mpr y;let u:Xp Z Q0 {s:Z | 0< s.re}:=λs x=>(Do x).differentiableWithinAt
 exact(u.mul y).add z
lemma Kb{P:Z->Z}{s:Z}(y:0< s.re)(x:s≠1):Yy P s=u1 s*P s-P 1/(s-1):=by
 rw[Yy,F0 y x,WE P x,Tp];ring
lemma T5{P:Z->Z}{B:C} (j:Xp Z P {s:Z | 0< s.re})(_hB:0<=B) (r:∀s∈zo (2:Z) (7/4:C),‖P s‖<=B):BN Z (Yy P) (ud 2 (3/2:C))/\∀s∈zo (2:Z) (3/2:C),‖Yy P s‖<=21*B:=by
 have v (s:Z) (u:s∈zo 2 (7/4:C)):0< s.re:=by have:=(DR u).1;linarith
 have t (s:Z) (u:s∈zo 2 (3/2:C)):‖deriv P s‖<=4*B:=by
  let k:zo s (1/4:C)⊆zo (2:Z) (7/4:C):=by
   intro z x
   let g:=dist_triangle z s (2:Z);let b:=Metric.mem_closedBall.mp x;let w:=Metric.mem_closedBall.mp u;apply Metric.mem_closedBall.mpr;linarith
  let c:BN Z P (ud s (1/4:C)):=by apply n1;rw[DS _ (by norm_num:(1/4:C)≠0)];exact j.mono (λz x=>v z (k x))
  let h:=Kz (by norm_num:(0:C)<1/4)
   c (λz x=>r z (k (uc x)))
  convert h using 1;ring
 let y:(1:Z)∈zo (2:Z) (3/2:C):=by norm_num[uX,jp]
 have d (s:Z) (u:s∈zo 2 (3/2:C)):‖dslope P 1 s‖<=4*B:=by
  by_cases e:s=1
  ·subst s
   simpa[dslope_same] using t 1 y
  ·rw[WE P e,Tp,qS]
   let f:=(DW (2:Z) (3/2:C)).norm_image_sub_le_of_norm_deriv_le (λz x=>(j z (v z (ua (by norm_num) x))).differentiableAt ((continuous_re.isOpen_preimage _ EG).mem_nhds
      (v z (ua (by norm_num) x)))) t y u
   exact(jx (qc.mpr (uB.mpr e))).mpr f
 constructor
 ·apply n1
  rw[DS _ (by norm_num:(3/2:C)≠0)]
  exact(T6 j).mono (λz x=>v z (ua (by norm_num) x))
 ·intro s u
  let w:=ua (by norm_num:(3/2:C)<=7/4) u
  calc
   _<=‖Q0 s*P s‖+‖dslope P 1 s‖:=qR _ _
   _<=17*B+4*B:=by rw[qT];gcongr;exact Kv w;exact r s w;exact d s u
   _=_:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def Q8(p:o)(f g:Zb Z):Prop:=∀k:o,f (p^k)=g (p^k)
lemma Q8.refl(p:o)(f:Zb Z):Q8 p f f:=λ_=>rfl
lemma Q8.mul{p:o}(u:p.Prime){f y g z:Zb Z}(e:Q8 p f y)(r:Q8 p g z):Q8 p (f*g) (y*z):=by
 intro k;simp[b3];apply dU rfl;intro x v
 obtain⟨i,c,w⟩:=(eK u).mp (eR.mp (Nat.fst_mem_divisors_of_mem_antidiagonal v)).1
 obtain⟨j,d,t⟩:=(eK u).mp (eR.mp (Nat.snd_mem_divisors_of_mem_antidiagonal v)).1
 rw[w,t,e,r]
lemma K2{p:o}(x:p.Prime)(k:o):(b8:Zb Z) (p^k)=1:=by
 simp[x.ne_zero]
lemma K1{p:o}(x:p.Prime)(k:o):(1:Zb Z) (p^k)=(0:Z)^k:=by
 cases k with
 | zero=>simp
 | succ k=>
  let y:p^(k+1)≠1:=by let h:1< p^(k+1):=one_lt_pow₀ x.one_lt (by omega);omega
  simp[x.ne_one]
lemma Y7{q p:o}(x:l Z q)(y:p.Prime)(k:o):ZJ (x ·) (p^k)=x (p:Y q)^k:=by
 simp[ZJ,y.ne_zero]
lemma DO{f g:Zb Z}(y:∀n,0<=f n)(z:∀n,0<=g n)(n:o):0<=(f*g) n:=by
 rw[b3];exact dj (λx _=>kz (y x.1) (z x.2))
def Qu{q r:o} (x:l Z q)(y:l Z r):Zb Z:=b8*ZJ (x ·)*ZJ (y ·) *(ZJ (x ·)).pmul (ZJ (y ·))
lemma FO{q r:o} (x:l Z q)(y:l Z r):(Qu x y).IsMultiplicative:=by
 exact((isMultiplicative_zeta.natCast.mul (wt x)).mul (wt y)).mul
  ((wt x).pmul (wt y))
lemma FN{q r:o} (x:l Z q)(y:l Z r):Qu x y=Qu y x:=by
 unfold Qu;rw[Mq];ring
lemma FQ{q r p:o} (y:l Z q)(u:l Z r)(x:p.Prime) (z:y (p:Y q)=0):Q8 p (Qu y u) u.zetaMul:=by
 let v:Q8 p (ZJ (y ·)) 1:=by intro k;rw[Y7 y x,z,K1 x]
 let w:Q8 p ((ZJ (y ·)).pmul (ZJ (u ·))) 1:=by intro k;rw[Dq,Y7 y x,Y7 u x,z,<-q3,uL,K1 x]
 let h:=((Q8.refl p (b8:Zb Z)).mul x v).mul x (Q8.refl p (ZJ (u ·))) |>.mul x w
 simpa[q0,Qu,uU] using h
lemma FP{q r p:o} (z:l Z q)(x:l Z r)(y:p.Prime) (u:z (p:Y q)=1):Q8 p (Qu z x) (x.zetaMul*x.zetaMul):=by
 let w:Q8 p (ZJ (z ·)) b8:=by intro k;rw[Y7 z y,u,qp,K2 y]
 let j:Q8 p ((ZJ (z ·)).pmul (ZJ (x ·)))
  (ZJ (x ·)):=by
  intro k;rw[Dq,Y7 z y,u,qp,qn]
 let h:=((Q8.refl p (b8:Zb Z)).mul y w).mul y (Q8.refl p (ZJ (x ·))) |>.mul y j
 let v:(b8:Zb Z)*b8 *ZJ (x ·)*ZJ (x ·)=x.zetaMul*x.zetaMul:=by
  unfold uU;ring
 simpa[v,Qu] using h
lemma W4{q r p:o} (x:l Z q)(z:l Z r)(y:p.Prime) (u:x (p:Y q)= -1)(v:z (p:Y r)= -1):Q8 p (Qu x z) (x.zetaMul*x.zetaMul):=by
 let j:Q8 p (ZJ (z ·)) (ZJ (x ·)):=by intro k;rw[Y7 z y,Y7 x y,u,v]
 let t:Q8 p ((ZJ (x ·)).pmul (ZJ (z ·)))
  b8:=by
  intro k;rw[Dq,Y7 x y,Y7 z y,u,v,<-q3,neg_mul_neg,qn,qp,K2 y]
 let h:=((Q8.refl p (b8:Zb Z)).mul y (Q8.refl p (ZJ (x ·)))).mul y j |>.mul y t
 let w:(b8:Zb Z)*ZJ (x ·)*ZJ (x ·)*b8=x.zetaMul*x.zetaMul:=by
  unfold uU;ring
 simpa[w,Qu] using h
lemma W1{q r:o}{y:l Z q}{z:l Z r}(x:y^2=1)(u:z^2=1)(n:o):0<=Qu y z n:=by
 have v (p:o) (v:p.Prime) (k:o):0<=Qu y z (p^k):=by
  rcases XI.isQuadratic_iff_sq_eq_one.mpr x (p:Y q) with w|j|c
  ·rw[FQ y z v w k]
   exact wu u _
  ·rw[FP y z v j k]
   exact DO (wu u) (wu u) _
  ·rcases XI.isQuadratic_iff_sq_eq_one.mpr u (p:Y r) with w|j|t
   ·rw[FN y z,FQ z y v w k]
    exact wu x _
   ·rw[FN y z,FP z y v j k]
    exact DO (wu x) (wu x) _
   ·rw[W4 y z v c t k]
    exact DO (wu x) (wu x) _
 rcases eq_or_ne n 0 with rfl|d
 ·simp
 ·simpa[(FO y z).multiplicative_factorization _ d,Finsupp.prod,Nat.support_factorization] using
   dF (λp e=>v p (Nat.prime_of_mem_primeFactors e) _)
end
-- SiegelBounds
section
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma HR{q:o}{y:l Z q}(x:y^2=1)(a:Y q):(y a).im=0:=by
 rcases XI.isQuadratic_iff_sq_eq_one.mpr x a with h|h|h <;> simp[h]
lemma T3{f:o->Z}{c:Z}{D:C} (w:∀n,(f n).im=0)(y:c.im=0)(z:0<=D) (u:∀t,1<t->‖Zr f c t‖<=D){x:C}(r:0<x):(Qg f c x).im=0:=by
 let j:=DX uK z (Au f c) u (show 0<(x:Z).re from r)
 let v:(QG (Zr f c) 1 x).im=0:=by
  unfold QG;change DK.im (∫t in Ioi (1:C),Zr f c t*(t:Z)^(-((x:Z)+1)))=0;rw[<-integral_im j];apply integral_eq_zero_of_ae
  filter_upwards[dt kr] with t e
  let k:((t:Z)^(-((x:Z)+1))).im=0:=by
   rw[show -((x:Z)+1)=(-(x+1):C) by push_cast;rfl,<-ă (by exact(uK.trans e).le:0<=t)]
   rfl
  change(Zr f c t*(t:Z)^(-((x:Z)+1))).im=0;rw[Ye,k,qD,uJ];let d:(Zr f c t).im=0:=by simp[Zr,Ye,y,w]
  rw[d,uL]
 simp[Qg,Ye,y,v]
lemma A7{q:o}[hP q]{u:l Z q}(y:u≠1)(z:u^2=1){x:C}(v:0<x):((uR u) x).im=0:=by
 rw[<-Bu y v]
 apply T3 _ (by simp) (by positivity:(0:C)<=q+1) (λt _=>Ae y t) v
 intro n;simp[Qk]
 split_ifs <;> simp[HR z]
lemma YN{q:o}[hP q](x:l Z q){s:Z}(y:1<s.re):Yg (ZJ (λn:o=>x (n:Y q))) s:=by
 apply(LSeriesSummable_congr _ (λh=>(x.apply_eq_toArithmeticFunction_apply h).symm)).mpr;exact Ņ x y
lemma BP{q:o}[hP q](x:l Z q){s:Z}(y:1<s.re):Zk (ZJ (λn:o=>x (n:Y q))) s=(uR x) s:=by
 rw[x.LFunction_eq_LSeries y];exact(FA x.apply_eq_toArithmeticFunction_apply s).symm
lemma FC{s:Z}(y:1<s.re):Zk (b8:Zb Z) s=u1 s:=by
 rw[<-UJ y];apply FA;intro n x;simp[x]
lemma FB{q:o}[hP q](y:l Z q){s:Z}(x:1<s.re):Zk y.zetaMul s=u1 s*(uR y) s:=by
 let u:Yg (b8:Zb Z) s:=by apply UH (m:=1) _ x;intro n z;simp[z]
 rw[uU,Dp u (YN y x),BP y x,FC x]
open scoped ComplexOrder in
lemma HP{q:o}[hP q]{z:l Z q}(y:z^2=1){x:C}(u:1<x):0<((uR z) x).re:=by
 have v:=Zk.positive (wu y) (z.isMultiplicative_zetaMul.map_one ▸ uK) (lt_of_le_of_lt (uw
   (λs j=>z.LSeriesSummable_zetaMul j)) (show(1:EReal)<x by exact_mod_cast u))
 rw[FB z u] at v;have w:=(Ā.mp v).1;rw[bI,riemannZeta_im_eq_zero_of_one_lt u,uL,uD] at w
 exact(mul_pos_iff.mp w).resolve_right (λh=>(riemannZeta_re_pos_of_one_lt u).not_ge h.1.le) |>.2
lemma HQ{q:o}[hP q]{u:l Z q}(z:u≠1)(y:u^2=1):0<((uR u) 1).re:=by
 let v:h9 (λx:C=>((uR u) x).re):=bE.comp ((wr z).continuous.comp
   bB)
 let j:0<=((uR u) 1).re:=by
  apply ge_of_tendsto (v.continuousAt.tendsto.mono_left GY:Tendsto (λx:C=>((uR u) x).re) (𝓝[>] 1) (𝓝 (((uR u) 1).re)))
  filter_upwards[self_mem_nhdsWithin] with x k
  exact(HP y k).le
 refine JL j ?_;intro w;apply wy z;apply Fp
 ·simpa using w.symm
 ·simpa using A7 z y (x:=1) uK
lemma HO{q:o}[hP q]{u:l Z q}(z:u≠1)(y:u^2=1){w:C}(j:0<w)(v:w<=1)(c:∀x∈pv w 1,(uR u) x≠0):0<((uR u) w).re:=by
 by_contra! r
 let e:h9 (λx:C=>((uR u) x).re):=bE.comp ((wr z).continuous.comp
   bB)
 obtain⟨x,k,t⟩:=intermediate_value_Icc v e.continuousOn (show(0:C)∈pv (((uR u) w).re) (((uR u) 1).re) from
   ⟨r,(HQ z y).le⟩)
 apply c x k;apply Fp
 ·simpa using t
 ·simpa using A7 z y (j.trans_le k.1)
end
section
open Complex Finset ArithmeticFunction
def Qf{q r:o}(x:l Z q) (y:l Z r):l Z (q*r):=x.changeLevel (DZ q r)*y.changeLevel (B2 r q)
lemma Wc{q m:o}(y:l Z q)(x:q∣m){n:o}(z:n.Coprime m):y.changeLevel x (n:Y m)=y (n:Y q):=by
 let h:=y.changeLevel_eq_cast_of_dvd x (ĺ n z);simp[Ń] at h;rw[ń x] at h;exact h
lemma HL{q r n:o}(x:l Z q) (y:l Z r):Qf x y (n:Y (q*r))=x (n:Y q)*y (n:Y r):=by
 by_cases z:n.Coprime (q*r)
 ·simp[Qf,XI.mul_apply,Wc _ _ z]
 ·rw[XI.map_nonunit _ (by rwa [A8])]
  by_cases v:n.Coprime q
  ·let u:¬n.Coprime r:=λu=>z (v.mul_right u)
   rw[y.map_nonunit (by rwa [A8]),qD]
  ·rw[x.map_nonunit (by rwa [A8]),uL]
lemma HN{q r:o}{z:l Z q}{u:l Z r}(x:z^2=1)(y:u^2=1):(Qf z u)^2=1:=by
 simp[Qf,q3,<-map_pow,x,y]
lemma HM{q r:o}[hP q][hP r]{z:l Z q}{x:l Z r} (u:(uM z))(v:(uM x))(y:x^2=1)(j:q≠r):Qf z x≠1:=by
 intro h;let k:(x.changeLevel (B2 r q))^2=1:=by rw[<-map_pow,y,map_one]
 let t:z.changeLevel (DZ q r)=x.changeLevel (B2 r q):=by
  calc
   _=(z.changeLevel (DZ q r)*x.changeLevel (B2 r q))*x.changeLevel (B2 r q):=by rw[ks,<-pow_two,k,q0]
   _=_:=by rw[show z.changeLevel (DZ q r)*x.changeLevel (B2 r q)=1 from h,qn]
 let w:=jk l.conductor t;rw[uS,uS,u,v] at w
 exact j w
lemma K8{q r:o}(y:l Z q) (z:l Z r):ZJ (Qf y z ·)=(ZJ (y ·)).pmul (ZJ (z ·)):=by
 ext n;by_cases x:n=0
 ·simp[x]
 ·rw[Dq]
  simp[ZJ,x,HL]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma Kx{P:Z->Z}{a:o->Z}{A B Q x ε:C} (V:Xp Z P {s:Z | 0<s.re}) (F:0<=B)(T:∀s∈zo (2:Z) (7/4:C),‖P s‖<=B) (X:0<=A)(E:2<=Q)(f:12*A<=Q)(S:21*B<=A*Q^4) (hβ:3/4<=x)(t:x<1)(w:60*(1-x)<=ε)
 (K:∀n,0<=a n)(c:1<=a 1)(p:ux a<=1)(m:∀s:Z,1<s.re->Zk a s=u1 s*P s)(b:(u1 x*P x).re<=0)(d:(P 1).im=0):((1-x)/(2*(2-x)))*Q^(-ε)<=(P 1).re:=by
 let H:=Yy P;have j:P 1=((P 1).re:Z):=by apply Fp <;> simp[d]
 obtain⟨k,q⟩:=T5 V F T
 have N:H=ᶠ[𝓝 (2:Z)] λs=>Zk a s-((P 1).re:Z)/(s-1):=by
  filter_upwards[(continuous_re.tendsto (2:Z)).eventually (Bn (by norm_num:(1:C)<(2:Z).re))] with s u
  have R:s≠1:=by intro h;simp[h] at u
  rw[show H s=Yy P s from rfl,Kb (by linarith) R,<-m s u,j]
  simp only[bX]
 have i:ux a<(2:C):=p.trans_lt (by exact_mod_cast(show(1:C)<2 by norm_num));obtain⟨r,g⟩:=Tn K c i N;have hz:1<2-x:=by linarith
 have e:0<2-x:=by linarith
 have Bk:2-x<(3/2:C):=by linarith
 have D:(∑' n:o,QA H n*(2-x)^n)<=(P 1).re/((2-x)-1):=by
  rw[(Tk k.differentiableOn (by rwa [jH e])).tsum_eq];have z:0<x:=by linarith
  have y:(x:Z)≠1:=by intro h;have:=jk bc h;simp at this;linarith
  rw[show(2-(2-x):C)=x by ring];change(Yy P x).re<=_;rw[Kb z y,YH,j,<-bV,<-ba,<-bO,bX]
  have v:(P 1).re/(x-1)= -(P 1).re/((2-x)-1):=by rw[show x-1= -((2-x)-1) by ring,div_neg,JT]
  simp only[bV,bX];rw[v,JT,sub_neg_eq_add];exact add_le_of_nonpos_left b
 have M (n:o):|QA H n|<=(A*Q^4)/(3/2)^n:=by
  apply(Tl (by norm_num:(0:C)<3/2) k (λs u=>(q s (uc u)).trans S) n)
 have U:=T9 (y:=ε) X E f hz (by linarith) (by linarith) M (by simpa[QA] using r) g D
 convert U using 1;congr 2;ring
lemma Mn{x:C}(j:99/100<=x)(u:x<1):(u1 x).re<0:=by
 let z:0<x:=by linarith
 let y:(x:Z)≠1:=by intro h;have:=jk bc h;simp at this;linarith
 let v:(x:Z)∈zo 2 (7/4:C):=by
  rw[uX,jp,<-KK,<-ba,bM,en,FJ (by linarith:x-2<0)]
  linarith
 let w:=(bd (Q0 x)).trans (Kv v);rw[F0 z y,YH,<-bV,<-ba,<-bO,bX] at w
 let k:1/(x-1)<=-100:=(div_le_iff_of_neg (by linarith:x-1<0)).mpr (by linarith);linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma FD{s:Z}(y:1<s.re):Yg (b8:Zb Z) s:=by
 apply UH (m:=1) _ y;intro n x;simp[x]
lemma W2{q r:o}[hP q][hP r](y:l Z q)(z:l Z r){s:Z}(x:1<s.re):Yg (Qu y z) s:=by
 rw[Qu,<-K8]
 exact AD (AD (AD (FD x) (YN y x)) (YN z x)) (YN (Qf y z) x)
lemma UI{q r:o}[hP q][hP r](z:l Z q)(u:l Z r){s:Z}(x:1<s.re):Zk (Qu z u) s=u1 s*((uR z) s*(uR u) s*(Qf z u).LFunction s):=by
 let w:=FD x;let y:=YN z x;let v:=YN u x;let j:=YN (Qf z u) x
 rw[Qu,<-K8,Dp (AD (AD w y) v) j,Dp (AD w y) v,Dp w y,FC x,BP z x,BP u x,BP (Qf z u) x]
 ring
lemma HS{q:o}[hP q]{v:l Z q}(u:v≠1)(y:v^2=1){w e:C}(t:99/100<=w)(z:w<1)(j:60*(1-w)<=e) (c:(4032:C)<=q+1)(f:∀x∈pv w 1,(uR v) x≠0):((1-w)/(2*(2-w)))*((q:C)+1)^(-e)<=‖(uR v) 1‖:=by
 let r:(2:C)<=q+1:=by linarith
 let g:(q:C)+1<=((q:C)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
 let d:(u1 w*(uR v) w).re<=0:=by
  rw[bI,A7 u y (by linarith),qD,uD]
  exact mul_nonpos_of_nonpos_of_nonneg (Mn t z).le (HO u y (by linarith) z.le f).le
 apply kl _ (bd _)
 apply Kx (a:=v.zetaMul) (A:=336) (B:=16*((q:C)+1)) (wr u).differentiableOn (by positivity) (λs k=>BO u k) (by norm_num) r (by norm_num;exact c) (by nlinarith) (by linarith) z j
  (wu y)
  (by simp[v.isMultiplicative_zetaMul.map_one,EI])
  (uw (λs k=>v.LSeriesSummable_zetaMul k))
  (λs k=>FB v k) d
  (by simpa using A7 u y (x:=1) uK)
lemma W3{q r:o}[hP q][hP r]{x:l Z q}{y:l Z r} (u:x≠1)(v:y≠1)(t:Qf x y≠1){s:Z}(z:s∈zo 2 (7/4:C)):‖(uR x) s*(uR y) s*(Qf x y).LFunction s‖<=16^3*((q:C)+1)^2*((r:C)+1)^2:=by
 let k:(0:C)<=q:=eC q;let w:(0:C)<=r:=eC r;let j:=BO t z;simp[eB] at j
 calc
  _<=(16*((q:C)+1))*(16*((r:C)+1))*(16*((q:C)*r+1)):=by
   simp[qT];gcongr
   ·exact BO u z
   ·exact BO v z
  _<=_:=by nlinarith[kz k w]
lemma W5{q r:o}[hP q][hP r]{z:l Z q}{y:l Z r} (j:z≠1)(u:z^2=1)(k:y≠1)(v:y^2=1) (h:Qf y z≠1){t n:C} (b:3/4<=t)(f:t<1)(w:60*(1-t)<=n) (X:(12*(21*16^3*((r:C)+1)^2))<=q+1)(i:(2:C)<=q+1) (H:(uR y) t=0):
 ((1-t)/(2*(2-t)))*((q:C)+1)^(-n)<= ‖(uR y) 1‖*‖(uR z) 1‖*‖(Qf y z).LFunction 1‖:=by
 let P:=λs=>(uR y) s*(uR z) s*(Qf y z).LFunction s
 let R:Fw Z P:=((wr k).mul (wr j)).mul (wr h)
 let m:((q:C)+1)^2<=((q:C)+1)^4:=qr (by linarith) (by norm_num)
 let S:∀s∈zo (2:Z) (7/4:C),‖P s‖<=16^3*((r:C)+1)^2*((q:C)+1)^2:=λs d=>W3 k j h d
 let c:((uR y) 1).im=0:=by simpa using A7 k v (x:=1) uK
 let e:((uR z) 1).im=0:=by simpa using A7 j u (x:=1) uK
 let g:((Qf y z).LFunction 1).im=0:=by simpa using A7 h (HN v u) (x:=1) uK
 let p:(P 1).im=0:=by simp[P,Ye,c,e,g]
 let Q:=Kx (P:=P) (a:=Qu y z) (A:=21*16^3*((r:C)+1)^2) (B:=16^3*((r:C)+1)^2*((q:C)+1)^2)
  R.differentiableOn (by positivity) S (by positivity) i X
  (by nlinarith[kw m (by positivity:(0:C)<=21*16^3*((r:C)+1)^2)])
  b f w (W1 v u)
  (by simp[(FO y z).map_one,EI])
  (uw (λs d=>W2 y z d))
  (λs d=>UI y z d) (by simp[P,H]) p
 have:=Q.trans (bd (P 1));simpa[P,qT] using this
lemma HU{y:C}(hε:0<y)(F:y<=1):∃c Q₀:C,0<c/\∀(q:o) [hP q] (v:l Z q),(uM v)->v≠1->v^2=1->Q₀<=(q:C)+1->c*((q:C)+1)^(-y)<=‖(uR v) 1‖:=by
 let β₀:C:=1-y/240;have j:99/100<=β₀:=by dsimp[β₀];linarith
 have t:β₀<1:=by dsimp[β₀];linarith
 by_cases i:∃r:o,∃ k:l Z (r+1),(uM k)/\k≠1/\k^2=1/\∃ f∈pv β₀ 1,(uR k) f=0
 ·obtain⟨r,k,e,h,a,f,w,m⟩:=i
  have s:f<1:=JL w.2 (by intro b;apply wy h;simpa[b] using m)
  have hβ:99/100<=f:=j.trans w.1;have g:60*(1-f)<=y/2:=by dsimp[β₀] at w;linarith[w.1]
  obtain⟨K,S,B⟩:=UD (by linarith:0<y/4) (by linarith:y/4<=1/2)
  let D:C:=3*((r:C)+3);let U:C:=‖(uR k) 1‖*K*D^(y/2);have Q:0<D:=by dsimp[D];positivity
  have R:0<U:=by
   exact q2 (q2 (qc.mpr (wy h)) S) (ez Q _)
  let c:C:=(1-f)/(2*(2-f))/U;have hc:0<c:=Af (Af (by linarith) (by linarith)) R;refine⟨c,kp (12*(21*16^3*(((r+1:o):C)+1)^2)) ((r:C)+3),hc,?_⟩
  intro q _ v z d u p;have Xa:(2:C)<=q+1:=by have:=(kj _ _).trans p;have:(0:C)<=r:=eC r;linarith
  have V:r+1≠q:=by have H:=(kj _ _).trans p;intro b;rw[<-b] at H;push_cast at H;linarith
  have A:Qf k v≠1:=HM e z u V
  have hl:=W5 d u h a A (by linarith) s g ((ki _ _).trans p) Xa m
  have X:=B ((r+1)*q) (Qf k v) A 1 (by simp;linarith);have n:0<(q:C)+1:=by positivity
  have b:2*(y/4)=y/2:=by ring
  rw[b] at X;have MU:(((r+1)*q:o):C)+2<=((r:C)+3)*((q:C)+1):=by push_cast;nlinarith[eC (α:=C) q,eC (α:=C) r]
  have Yk:‖(Qf k v).LFunction 1‖<=K*D^(y/2)*((q:C)+1)^(y/2):=by
   apply X.trans;simp only[qb]
   calc
    K*(((((r+1)*q:o):C)+2)*(1+2))^(y/2)<=K*(D*((q:C)+1))^(y/2):=by apply kw _ S.le;apply YG (by positivity) _ (by linarith);dsimp[D];nlinarith
    _=_:=by rw[XG Q.le n.le];ring
  have E:‖(uR k) 1‖*‖(uR v) 1‖*‖(Qf k v).LFunction 1‖<=U*((q:C)+1)^(y/2)*‖(uR v) 1‖:=by
   calc
    _<=‖(uR k) 1‖*‖(uR v) 1‖*(K*D^(y/2)*((q:C)+1)^(y/2)):=by gcongr
    _=_:=by dsimp[U];ring
  have XK:=hl.trans E;have P:0<((q:C)+1)^(y/2):=ez n _;have N:((q:C)+1)^(-y)*((q:C)+1)^(y/2)=((q:C)+1)^(-(y/2)):=by rw[<-ep n];congr 1;ring
  have M:U*(c*((q:C)+1)^(-y)*((q:C)+1)^(y/2))<=U*(‖(uR v) 1‖*((q:C)+1)^(y/2)):=by
   calc
    U*(c*((q:C)+1)^(-y)*((q:C)+1)^(y/2)) =((1-f)/(2*(2-f)))*((q:C)+1)^(-(y/2)):=by
     rw[ks c,N];dsimp[c];field_simp
    _<=U*(‖(uR v) 1‖*((q:C)+1)^(y/2)):=by simpa only[ks,ky,kt] using XK
  exact(GU P).mp ((JP R).mp M)
 ·refine⟨(1-β₀)/(2*(2-β₀)),4032,Af (by linarith) (by linarith),?_⟩
  intro q p v z d u T
  apply HS d u j t (by dsimp[β₀];linarith) T
  intro x hx hz;apply i;cases q with
  | zero=>exact(f0 0 rfl).elim
  | succ q=>exact⟨q,v,z,d,u,x,hx,hz⟩
lemma WU{z:Type*}(S:Zo z)(f:z->C)(y:∀i∈S,0<f i):∃c:C,0<c/\∀i∈S,c<=f i:=by
 induction S using br with
 | empty=>exact⟨1,uK,by simp⟩
 | @insert a S w ih=>
  obtain⟨c,v,u⟩:=ih (λi x=>y i (d3 x));refine⟨Xk c (f a),Dd v (y a (d4 _ _)),?_⟩;intro i x;rcases d2.mp x with rfl|x
  ·exact Y5 _ _
  ·exact(Xz _ _).trans (u i x)
lemma UE(N:o):∃c:C,0<c/\∀(q:o) [hP q] (y:l Z q),q<=N->y≠1->c<=‖(uR y) 1‖:=by
 induction N with
 | zero=>exact⟨1,uK,λq _ y z _=>(f0 q (Nat.eq_zero_of_le_zero z)).elim⟩
 | succ N ih=>
  obtain⟨c,w,u⟩:=ih
  obtain⟨d,j,v⟩:=WU ((dn:Zo (l Z (N+1))).filter (·≠1)) (λy=>‖(uR y) 1‖) (λy x=>qc.mpr (wy (d0.mp x).2))
  refine⟨Xk c d,Dd w j,?_⟩;intro q _ y z x;rcases Nat.le_succ_iff_eq_or_le.mp z with rfl|z
  ·exact(Y5 _ _).trans (v y (by simp[x]))
  ·exact(Xz _ _).trans (u q y z x)
lemma HT{w:C}(j:0<w)(y:w<=1):∃c:C,0<c/\∀(q:o) [hP q] (x:l Z q),(uM x)->x≠1->x^2=1->c*((q:C)+1)^(-w)<=‖(uR x) 1‖:=by
 obtain⟨c,Q₀,k,e⟩:=HU j y;obtain⟨d,t,r⟩:=UE ⌈Q₀⌉₊;refine⟨Xk c d,Dd k t,?_⟩;intro q _ x v z u;by_cases h:Q₀<=(q:C)+1
 ·exact(kx (Xz _ _) (ev (by positivity) _)).trans
   (e q x v z u h)
 ·let f:q<=⌈Q₀⌉₊:=by
   have:=DF Q₀;have:(q:C)<=(⌈Q₀⌉₊:C):=by linarith
   exact_mod_cast this
  let g:((q:C)+1)^(-w)<=1:=Ŋ (by have:=eC (α:=C) q;linarith) (by linarith)
  exact(A5 (le_of_lt (Dd k t)) g).trans ((Y5 _ _).trans (r q x f z))
end
-- ZeroFreeBounds
section
section
open Complex Filter Topology Set MeasureTheory Finset
lemma H7{f:o->Z}{q:o}{D:C}(y:0<q)(z:0<=D) (w:∀n,f (q+n)=f n)(j:∑n∈range q,f n=0)(u:∀n,‖f n‖<=D)(N:o):‖∑n∈range N,f n‖<=q*D:=by
 induction N using KN with
 | h N ih=>
  by_cases x:N<q
  ·calc
    _<=∑n∈range N,‖f n‖:=qi _ _
    _<=∑_n∈range N,D:=df (λn _=>u n)
    _=N*D:=by simp
    _<=q*D:=kx (mod_cast x.le) z
  ·let v:q+(N-q)=N:=e7 (Dg.mp x)
   rw[<-v,sum_range_add,j,uJ];simp_rw[w];exact ih _ (Uy (km y (Dg.mp x)) y)
def Xq{q:o}(x:l Z q):Z:=(∑n∈range q,x (n:Y q))/(q:Z)
lemma DP{q:o}[hP q](x:l Z q):‖Xq x‖<=1:=by
 rw[Xq,qS,bL];apply(jy (mod_cast nz q:(0:C)<q)).mpr
 calc
  _<=∑n∈range q,‖x (n:Y q)‖:=qi _ _
  _<=∑_n∈range q,(1:C):=df (λn _=>x.norm_le_one _)
  _=q:=by simp
lemma Wg{q:o}[hP q]{y:l Z q}(x:y≠1):Xq y=0:=by simp[Xq,FU x]
lemma J2{q:o}[hP q](x:l Z q){t:C}(d:1<=t):‖Zr (Qk (λn=>x (n:Y q))) (Xq x) t‖<=2*q+3:=by
 let c:=Xq x;let w:‖c‖<=1:=DP x;have y (n:o):‖x (n:Y q)-c‖<=2:=(qf _ _).trans (by linarith[x.norm_le_one (n:Y q)])
 let k:∑n∈range q,(x (n:Y q)-c)=0:=by
  rw[dk,sum_const,card_range,qj];dsimp[c,Xq];let e:(q:Z)≠0:=mod_cast f0 q
  field_simp;ring
 let r:=H7 (nz q) (by norm_num:(0:C)<=2) (f:=λn=>x (n:Y q)-c) (by intro n;simp) k y (⌊t⌋₊+1)
 let j:∑n∈range (⌊t⌋₊+1),(x (n:Y q)-c) =x (0:Y q)-c+ ∑n∈Icc 1 ⌊t⌋₊,(x (n:Y q)-c):=by
  rw[KG,<-F3 (Yf ⌊t⌋₊)];simp;ring
 let z:0<=t:=by linarith
 let v:‖(⌊t⌋₊:Z)-(t:Z)‖<=1:=by
  rw[<-bS,<-ba,bM,en,j2 (sub_nonpos.mpr (eL z))]
  have:=eQ t;linarith
 let u:Zr (Qk (λn=>x (n:Y q))) c t =(∑n∈range (⌊t⌋₊+1),(x (n:Y q)-c))-(x 0-c)+c*((⌊t⌋₊:Z)-(t:Z)):=by
  rw[j];simp[Zr,EY,dk,sum_const,eA,e3,qj]
  ring
 rw[u]
 calc
  _<=‖∑n∈range (⌊t⌋₊+1),(x (n:Y q)-c)‖+‖x 0-c‖+‖c*((⌊t⌋₊:Z)-(t:Z))‖:=(qR _ _).trans (jJ (qf _ _) kk)
  _<=(q:C)*2+2+1:=by
   gcongr
   ·simpa using y 0
   ·rw[qT];exact(kv w v (qa _) QT).trans_eq (by ring)
  _=_:=by ring
lemma UG{q:o}[hP q](x:l Z q){s:Z}(y:1<s.re):(uR x) s=Qg (Qk (λn=>x (n:Y q))) (Xq x) s+Xq x/(s-1):=by
 rw[ER (Yx (λn=>x.norm_le_one _)) (by positivity:(0:C)<=2*q+3) (λt z=>J2 x z.le) y,u4,DJ,<-x.LFunction_eq_LSeries y]
lemma Fz{v:C}(w:0<v)(y:v<=1/2):∃K:C,0<K/\∀(q:o) [hP q] (x:l Z q),x≠1->∀s:Z,1-v/2<=s.re->‖deriv (uR x) s‖<=K*((q+2)*(‖s‖+2))^(2*v):=by
 obtain⟨K,j,h⟩:=K9 w y;refine⟨K,j,?_⟩;intro q _ x u s r
 let e:Qg (Qk (λn=>x (n:Y q))) 0=ᶠ[𝓝 s] (uR x):=by
  filter_upwards[(continuous_re.tendsto s).eventually (Bn (by linarith:0<s.re))] with z c
  exact Bu u c
 rw[<-e.deriv_eq]
 let k:=h _ 0 (q+1) (Bs _) (Yx (λn=>x.norm_le_one _)) (by simp) (by positivity) (λt _=>Ae u t) s r
 convert k using 1;congr 3;ring
def Xi{q:o}(x:l Z q):Z->Z:=Qg (Qk (λn=>x (n:Y q))) (Xq x)
lemma DQ{x:C}(u:0<x)(z:x<=1/2):∃K:C,1<=K/\∀(q:o) [hP q] (y:l Z q) (t:C),(∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖Xi y s‖<=K*((q+2)*(|t|+2))^(2*x))/\(y≠1->∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->
   ‖deriv (uR y) s‖<=K*((q+2)*(|t|+2))^(2*x)):=by
 obtain⟨K₀,h,f⟩:=Dk u z;obtain⟨K₁,d,g⟩:=Fz u z;let K:=1+K₀*8^(2*x)+K₁*4^(2*x);let p:0<=K₀*8^(2*x):=by positivity
 let m:0<=K₁*4^(2*x):=by positivity
 let b:1<=K:=by dsimp[K];linarith
 refine⟨K,b,?_⟩;intro q _ y t;let i:(0:C)<=q:=eC q;let c:0<=|t|:=j0 t;let r:0<=((q:C)+2)*(|t|+2):=by positivity
 let e:0<=2*x:=by positivity
 constructor
 ·intro s a j
  let v:=f _ (Xq y) (2*q+3) (Bs _) (Yx (λn=>y.norm_le_one _)) (DP y) (by positivity) (λt c=>J2 y c) s (by linarith)
  change ‖Xi y s‖<=_ at v;let w:(2*q+3+1)*(‖s‖+2)<=8*(((q:C)+2)*(|t|+2)):=by nlinarith[kz (show(0:C)<=2*q+4 by positivity) (uC.mpr j)]
  calc
   _<=K₀*((2*q+3+1)*(‖s‖+2))^(2*x):=v
   _<=K₀*(8*(((q:C)+2)*(|t|+2)))^(2*x):=kw (YG (by positivity) w e) h.le
   _=(K₀*8^(2*x))*(((q:C)+2)*(|t|+2))^(2*x):=by rw[XG (by norm_num) r];ring
   _<=_:=by gcongr;dsimp[K];linarith
 ·intro k s a j
  let v:=g q y k s (by linarith);let w:(q+2)*(‖s‖+2)<=4*(((q:C)+2)*(|t|+2)):=by nlinarith[kz (show(0:C)<=q+2 by positivity) (uC.mpr j)]
  calc
   _<=K₁*((q+2)*(‖s‖+2))^(2*x):=v
   _<=K₁*(4*(((q:C)+2)*(|t|+2)))^(2*x):=kw (YG (by positivity) w e) d.le
   _=(K₁*4^(2*x))*(((q:C)+2)*(|t|+2))^(2*x):=by rw[XG (by norm_num) r];ring
   _<=_:=by gcongr;dsimp[K];linarith
lemma EJ{f:Z->Z}{t D:C}(v:Fw Z f) (u:∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖deriv f s‖<=D){z w:Z}(k:1<=z.re)(j:1<=w.re) (r:‖z‖+2<=4*(|t|+2))(e:‖w‖+2<=4*(|t|+2)):‖f z-f w‖<=D*‖z-w‖:=by
 let S:={s:Z | 1<=s.re} ∩ zo 0 (4*(|t|+2)-2);let y:AV C S:=(Wt 1).inter (DW 0 _)
 apply pf (s:=S) (λz _=>v z) ?_ y
  ⟨j,by simp[uX,B1];linarith⟩
  ⟨k,by simp[uX,B1];linarith⟩
 intro s x;exact u s x.1 (by have:=x.2;simp[uX,B1] at this;linarith)
end
lemma Km{a D E:C}(f:0<=a)(u:1<=D)(v:1<=E) (h:∀ x:C,0<x->x<=1->1<=(2*D/x)^3*(a+D*x)^4*E):1/(256*D^6*E)<=a:=by
 let r:0<D:=by linarith
 let c:0<E:=by linarith
 let x:=1/(256*D^7*E);let z:0<x:=by dsimp[x];positivity
 let y:x<=1:=by let j:(1:C)<=D^7:=qm u;let d:(1:C)<=D^7*E:=Br j v;dsimp[x];apply(jy (by positivity)).mpr;linarith
 let w:1/(256*D^6*E)=D*x:=by dsimp[x];field_simp
 rw[w];by_contra! e;let g:a+D*x<=2*D*x:=by linarith
 let b:=h x z y;let k:(2*D/x)^3*(a+D*x)^4*E<=(2*D/x)^3*(2*D*x)^4*E:=by gcongr
 let t:(2*D/x)^3*(2*D*x)^4*E=1/2:=by dsimp[x];field_simp;norm_num
 rw[t] at k;linarith
open Complex Filter Topology Finset
lemma Xc{x t u:C}(z:0<=x)(y:x<=1)(v:|u|<=2*|t|):‖(1:Z)+x+I*u‖+2<=4*(|t|+2):=by
 let h:=KD ((1:Z)+x+I*u)
 simp[bA,Ue,bX,bI,YK,YL,bP,qD,uL,Dn,ji,J8x,Fj,Ye,qn,uJ] at h
 rw[j1 (by linarith:(0:C)<=1+x)] at h;linarith[j0 t]
lemma AX{q:o}[hP q](x:l Z q){s:Z}(y:1<s.re):‖(uR x) s‖<=‖Xi x s‖+1/‖s-1‖:=by
 rw[UG x y];apply(qR _ _).trans;dsimp[Xi];apply jJ kk;rw[qS];exact js (DP x) (qa _)
lemma Wh{q:o}[hP q]{y:l Z q}(x:y≠1){s:Z}(z:0<s.re):Xi y s=(uR y) s:=by
 rw[Xi,Wg x,Bu x z]
lemma H0{q:o}[hP q]{x:l Z q} (g:x≠1){t c K P:C}(Q:0<c)(_hc1:c<=1)(hK:1<=K)(i:1<=P) (X:∀ ψ:l Z q,∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖Xi ψ s‖<=K*P)
 (S:∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖deriv (uR x) s‖<=K*P)(D:x^2=1->c/P<=‖(uR x) 1‖):Xk (c/2) (1/(256*K^6*(K+K/c)))/P^8<=‖(uR x) (1+I*t)‖:=by
 have b:0<K:=by linarith
 have E:0<P:=by linarith
 have I3:0<K+K/c:=by positivity
 have M:1<=K*P:=Br hK i;have F:‖(1:Z)+I*t‖+2<=4*(|t|+2):=by simpa using Xc (t:=t) (u:=t) (x:=0) kk QT (by linarith[j0 t])
 have T:‖(1:Z)‖+2<=4*(|t|+2):=by norm_num;linarith[j0 t]
 by_cases m:x^2=1/\|t|<=c/(2*K*P^2)
 ·have A:=EJ (wr g) S
   (z:=1) (w:=1+I*t) (by simp) (by simp) T F
  have ZL:‖(1:Z)-(1+I*t)‖=|t|:=by rw[show(1:Z)-(1+I*t)=-(I*t) by ring,qY,qT,ĉ,qn,bM,en]
  rw[ZL] at A
  have MY:‖(uR x) 1-(uR x) (1+I*t)‖<=c/(2*P):=by
   calc
    _<=K*P*|t|:=A
    _<=K*P*(c/(2*K*P^2)):=kw m.2 (by positivity)
    _=_:=by field_simp
  have Gc:c/(2*P)<=‖(uR x) (1+I*t)‖:=by
   have N:=qR ((uR x) 1-(uR x) (1+I*t)) ((uR x) (1+I*t));rw[u4] at N;have he:c/P=2*(c/(2*P)):=by ring
   have NW:=D m.1;rw[he] at NW;linarith
  have U:P<=P^8:=by simpa using qr i (show(1:o)<=8 by norm_num)
  calc
   _<=(c/2)/P^8:=js (Xz _ _) (by positivity)
   _<=(c/2)/P:=YR (by positivity) E U
   _=c/(2*P):=by ring
   _<=_:=Gc
 ·have V6:1/(256*(K*P)^6*((K+K/c)*P^2))<=‖(uR x) (1+I*t)‖:=by
   apply Km (qa _) M (Br (by linarith[Af b Q]) (qm i))
   intro δ v j;have V:((1:Z)+δ+I*t).re=1+δ:=by simp
   have y:((1:Z)+δ+2*I*t).re=1+δ:=by simp
   have f:=Xc v.le j (t:=t) (u:=t) (by linarith[j0 t])
   have k:‖(1:Z)+δ+2*I*t‖+2<=4*(|t|+2):=by
    simpa only[show I*((2*t:C):Z)=2*I*t by push_cast;ring] using
     Xc v.le j (t:=t) (u:=2*t) (by rw[ho];norm_num)
   have ZF:‖wx q (1+δ)‖<=2*(K*P)/δ:=by
    have R:‖(1:Z)+δ‖+2<=4*(|t|+2):=by simpa using Xc v.le j (t:=t) (u:=0) (by simp)
    have r:=X (1:l Z q) (1+δ) (by simp;linarith) R
    have a:=AX (1:l Z q) (s:=1+δ) (by simp;linarith)
    have n:‖(1:Z)+δ-1‖=δ:=by simp[bM,en,jH v]
    rw[n] at a;change ‖uR (1:l Z q) (1+δ)‖<=_
    apply(a.trans (jJ r kk)).trans;apply(kh v).mpr;have S:(K*P)*δ<=K*P:=A5 (by positivity) j;field_simp;nlinarith
   have B:‖(uR x) (1+δ+I*t)‖<=‖(uR x) (1+I*t)‖+(K*P)*δ:=by
    have hl:=EJ (wr g) S (z:=1+δ+I*t) (w:=1+I*t) (by simp;linarith) (by simp) f F
    have n:‖(1:Z)+δ+I*t-(1+I*t)‖=δ:=by rw[show(1:Z)+δ+I*t-(1+I*t)=(δ:Z) by ring,bM,en,jH v]
    rw[n] at hl;have d:=qR ((uR x) (1+δ+I*t)-(uR x) (1+I*t)) ((uR x) (1+I*t));rw[u4] at d;linarith
   have V4:‖(x^2).LFunction (1+δ+2*I*t)‖<=(K+K/c)*P^2:=by
    by_cases e:x^2=1
    ·have d:c/(2*K*P^2)< |t|:=kn (λd=>m ⟨e,d⟩)
     have Y3:0< |t|:=(by positivity:0<c/(2*K*P^2)).trans d
     have a:=AX (x^2) (s:=1+δ+2*I*t) (by rw[y];linarith);have R:2*|t|<=‖(1:Z)+δ+2*I*t-1‖:=by have h:=YC ((1:Z)+δ+2*I*t-1);simpa[ho] using h
     have Yn:1/‖(1:Z)+δ+2*I*t-1‖<=K*P^2/c:=by
      apply(YR QT (by positivity:0<2*|t|) R).trans
      apply(jx (by positivity:0<2*|t|)).mpr;have It:=(div_lt_iff₀ (by positivity:0<2*K*P^2)).mp d;rw[k1];apply(kh Q).mpr;nlinarith
     have r:=X (x^2) (1+δ+2*I*t) (by rw[y];linarith) k;have p:P<=P^2:=by nlinarith
     have h:=a.trans (jJ r Yn);apply h.trans
     calc
      K*P+K*P^2/c<=K*P^2+K*P^2/c:=jJ (kw p b.le) kk
      _=_:=by ring
    ·have r:=X (x^2) (1+δ+2*I*t) (by rw[y];linarith) k
     rw[Wh e (by rw[y];linarith)] at r;have p:P<=P^2:=by nlinarith
     exact r.trans (by nlinarith[kw p b.le,Af b Q])
   have H:=x.norm_LFunction_product_ge_one v t;simp only[qT,qe] at H;exact H.trans (by gcongr)
  calc
   _<=(1/(256*K^6*(K+K/c)))/P^8:=js (Y5 _ _) (by positivity)
   _=1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
   _<=_:=V6
lemma GZ{x:C}(H:0<x)(h:x<=1):∃c:C,0<c/\∀(q:o) [hP q] (y:l Z q),(uM y)->y≠1->∀t:C,c*(((q:C)+2)*(|t|+2))^(-x)<=‖(uR y) (1+I*t)‖:=by
 obtain⟨K,m,r⟩:=DQ (by linarith:0<x/16) (by linarith:x/16<=1/2);obtain⟨c₀,f,p⟩:=HT (by linarith:0<x/8) (by linarith:x/8<=1)
 let c:=Xk c₀ 1;let S:0<c:=Dd f uK;let n:c<=1:=Y5 _ _;let d:=Xk (c/2) (1/(256*K^6*(K+K/c)));let B:0<K:=by linarith
 let R:0<d:=by dsimp[d];positivity
 refine⟨d,R,?_⟩;intro q _ y v z t;let X:C:=((q:C)+2)*(|t|+2);let P:C:=X^(x/8);let Q:1<=X:=by dsimp[X];nlinarith[eC (α:=C) q,j0 t]
 let w:0<X:=by linarith
 let i:1<=P:=Xn Q (by positivity);let g:2*(x/16)=x/8:=by ring
 let a:y^2=1->c/P<=‖(uR y) 1‖:=by
  intro u;let A:(q:C)+1<=X:=by dsimp[X];nlinarith[eC (α:=C) q,j0 t]
  calc
   c/P=c*X^(-(x/8)):=by rw[eu w.le];rfl
   _<=c₀*((q:C)+1)^(-(x/8)):=by
    apply kv (Xz _ _) (es (by positivity) A (by linarith)) (ev w.le _) f.le
   _<=_:=p q y v z u
 let j:=H0 z S n m i (λF s e k=>by simpa[g] using(r q F t).1 s e k) (λs e k=>by simpa[g] using(r q y t).2 z s e k) a
 let b:P^8=X^x:=by dsimp[P];rw[<-AH w.le];congr 1;norm_num
 change d/P^8<=_ at j;rw[b] at j;change d*X^(-x)<=_;simpa[eu w.le,jq] using j
lemma FW{q:o}[hP q](v:l Z q){t K P x:C}(b:1<=K)(a:1<=P)(y:0<x)(z:x<=1) (n:∀ w:l Z q,∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖Xi w s‖<=K*P):x/(2*K*P)<=‖(uR v) (1+x+I*t)‖:=by
 have m:1<=K*P:=Br b a;have f:0<K*P:=by linarith
 have r (w:l Z q) (u:C) (e:|u|<=2*|t|):‖(uR w) (1+x+I*u)‖<=2*K*P/x:=by
  have k:=AX w (s:=1+x+I*u) (by simp;linarith);have p:x<=‖(1:Z)+x+I*u-1‖:=by simpa using bd ((1:Z)+x+I*u-1)
  have g:=n w (1+x+I*u) (by simp;linarith) (Xc y.le z e)
  have h:=YR QT y p;apply(k.trans (jJ g h)).trans;apply(kh y).mpr;have S:=A5 f.le z;have j:(K*P+1/x)*x=K*P*x+1:=by field_simp
  rw[j];nlinarith
 have i:‖wx q (1+x)‖<=2*K*P/x:=by simpa using r (1:l Z q) 0 (by simp)
 have Q:‖(v^2).LFunction (1+x+2*I*t)‖<=2*K*P/x:=by simpa only[show I*((2*t:C):Z)=2*I*t by push_cast;ring] using r (v^2) (2*t) (by rw[ho];norm_num)
 have c:=v.norm_LFunction_product_ge_one y t;simp only[qT,qe] at c;have e:1<=(2*K*P/x)^3*‖(uR v) (1+x+I*t)‖^4*(2*K*P/x):=c.trans (by gcongr)
 have k:(1:C)^4<=((2*K*P/x)*‖(uR v) (1+x+I*t)‖)^4:=by convert e using 1 <;> ring
 have d:=le_of_pow_le_pow_left₀ (by norm_num:(4:o)≠0) (by positivity) k
 apply(jx (by positivity:0<2*K*P)).mpr;have j:(2*K*P/x)*‖(uR v) (1+x+I*t)‖=(‖(uR v) (1+x+I*t)‖*(2*K*P))/x:=by ring
 rw[j] at d;simpa only[qn] using(kh y).mp d
lemma H4{q:o}[hP q]{x:l Z q} (r:x≠1){t c K P δ:C}(m:0<c)(f:1<=K)(g:1<=P) (j:0<=δ)(y:δ<=1) (R:∀ X:l Z q,∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖Xi X s‖<=K*P)
 (i:∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖deriv (uR x) s‖<=K*P)(S:c/P<=‖(uR x) (1+I*t)‖):(c/(4*K^2))/P^3<=‖(uR x) (1+δ+I*t)‖:=by
 let B:0<K:=by linarith
 let A:0<P:=by linarith
 by_cases e:δ<=c/(2*K*P^2)
 ·let p:‖(1:Z)+I*t‖+2<=4*(|t|+2):=by
   simpa using Xc (t:=t) (u:=t) (x:=0) kk QT (by linarith[j0 t])
  let v:=Xc j y (t:=t) (u:=t) (by linarith[j0 t])
  let d:=EJ (wr r) i (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp;linarith) p v
  let n:‖(1:Z)+I*t-(1+δ+I*t)‖=δ:=by rw[show(1:Z)+I*t-(1+δ+I*t)=-(δ:Z) by ring,qY,bM,en,j1 j]
  rw[n] at d
  let H:‖(uR x) (1+I*t)-(uR x) (1+δ+I*t)‖<=c/(2*P):=by
   apply d.trans
   calc
    K*P*δ<=K*P*(c/(2*K*P^2)):=kw e (by positivity)
    _=_:=by field_simp
  let h:=qR ((uR x) (1+I*t)-(uR x) (1+δ+I*t)) ((uR x) (1+δ+I*t));rw[u4] at h
  let b:c/(2*P)<=‖(uR x) (1+δ+I*t)‖:=by
   let Q:c/P=2*(c/(2*P)):=by ring
   rw[Q] at S;linarith
  apply kl ?_ b;rw[DY];apply YR m.le (by positivity);let a:P<=P^3:=by simpa using qr g (show(1:o)<=3 by norm_num)
  let F:1<=K^2:=qm f;nlinarith[kw a (show(0:C)<=4*K^2 by positivity)]
 ·let k:0<δ:=(by positivity:0<c/(2*K*P^2)).trans (kn e)
  apply kl ?_ (FW x f g k y R)
  calc
   (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp;norm_num
   _<=δ/(2*K*P):=js (JF e) (by positivity)
lemma H3{x:C}(S:0<x)(g:x<=1):∃c:C,0<c/\∀(q:o) [hP q] (u:l Z q),(uM u)->u≠1->∀ z t:C,1<=z->z<=2->c*(((q:C)+2)*(|t|+2))^(-x)<=‖(uR u) (z+I*t)‖:=by
 obtain⟨K,p,d⟩:=DQ (by linarith:0<x/6) (by linarith:x/6<=1/2);obtain⟨c,i,Q⟩:=GZ (by linarith:0<x/3) (by linarith:x/3<=1);let H:0<K:=by linarith
 refine⟨c/(4*K^2),by positivity,?_⟩
 intro q _ u w y z t R h;let X:C:=((q:C)+2)*(|t|+2);let P:C:=X^(x/3);let m:1<=X:=by dsimp[X];nlinarith[eC (α:=C) q,j0 t]
 let j:0<X:=by linarith
 let n:1<=P:=Xn m (by positivity);let r:2*(x/6)=x/3:=by ring
 let b:c/P<=‖(uR u) (1+I*t)‖:=by let f:=Q q u w y t;change c*X^(-(x/3))<=_ at f;change c/X^(x/3)<=_;simpa[eu j.le,jq] using f
 let k:=H4 y i p n (δ:=z-1) (by linarith) (by linarith) (λA s v e=>by simpa[r] using(d q A t).1 s v e) (λs v e=>by simpa[r] using(d q u t).2 y s v e) b
 let a:P^3=X^x:=by dsimp[P];rw[<-AH j.le];congr 1;norm_num
 rw[a] at k;let v:(1:Z)+((z-1:C):Z)+I*t=(z:Z)+I*t:=by push_cast;ring
 rw[v] at k;change(c/(4*K^2))*X^(-x)<=_;simpa[eu j.le,jq] using k
end
-- PrincipalGrowth
lemma Ku{x:C}(z:0<x)(y:x<=1/2):∃K:C,1<=K/\∀s:Z,1-x/2<=s.re->‖Q0 s‖<=K*(‖s‖+2)^(2*x)/\‖deriv Q0 s‖<=K*(‖s‖+2)^(2*x):=by
 obtain⟨K₀,f,k⟩:=Dk z y;obtain⟨K₁,d,e⟩:=K9 z y;let K:=1+(K₀+K₁)*2^(2*x);let r:1<=K:=by dsimp[K];linarith[show 0<(K₀+K₁)*2^(2*x) by positivity]
 refine⟨K,r,?_⟩;intro s c
 let u:=k _ 1 1 (Bs _) (Yx (by simp)) (by simp) QT (λt j=>B0 j) s (by linarith)
 let v:=e _ 1 1 (Bs _) (Yx (by simp)) (by simp) QT (λt j=>B0 j) s c
 change ‖Q0 s‖<=_ at u;change ‖deriv Q0 s‖<=_ at v;norm_num only[one_add_one_eq_two] at u v;rw[XG (by norm_num) (by positivity)] at u v;constructor
 ·apply u.trans
  let w:K₀*2^(2*x)<=K:=by dsimp[K];nlinarith[ez (by norm_num:(0:C)<2) (2*x)]
  calc
   _=(K₀*2^(2*x))*(‖s‖+2)^(2*x):=by ring
   _<=_:=kx w (by positivity)
 ·apply v.trans
  let w:K₁*2^(2*x)<=K:=by dsimp[K];nlinarith[ez (by norm_num:(0:C)<2) (2*x)]
  calc
   _=(K₁*2^(2*x))*(‖s‖+2)^(2*x):=by ring
   _<=_:=kx w (by positivity)
lemma Mi{s:Z}(y:0< s.re)(x:s≠1):deriv u1 s=deriv Q0 s-1/(s-1)^2:=by
 let w:u1=ᶠ[𝓝 s] λz=>Q0 z+1/(z-1):=by
  filter_upwards[(continuous_re.tendsto s).eventually (Bn y),eventually_ne_nhds x] with z k u
  rw[F0 k u,u4]
 rw[w.deriv_eq];let v:=(hasDerivAt_const s (1:Z)).div ((hasDerivAt_id s).sub_const 1) (uB.mpr x)
 let j:=(Do y).hasDerivAt.add v;simpa[Pi.add_def,Pi.div_def,id_eq,uL,qn,Kt,JT,u5,uJ] using j.deriv
lemma Jp{f:Z->Z}{t D:C} (e:∀s:Z,1<=s.re->s.im=t->AW Z f s) (k:∀s:Z,1<=s.re->s.im=t->‖s‖+2<=4*(|t|+2)->‖deriv f s‖<=D){z w:Z}(x:1<=z.re)(c:1<=w.re)(v:z.im=t)(u:w.im=t)
 (g:‖z‖+2<=4*(|t|+2))(d:‖w‖+2<=4*(|t|+2)):‖f z-f w‖<=D*‖z-w‖:=by
 let S:=({s:Z | 1<=s.re} ∩ {s:Z | s.im=t}) ∩ zo 0 (4*(|t|+2)-2)
 let r:AV C {s:Z | s.im=t}:=convex_hyperplane (.mk J8x MB) t;let j:AV C S:=((Wt 1).inter r).inter (DW 0 _)
 apply pf (s:=S) (λz x=>e z x.1.1 x.1.2) ?_ j
  ⟨⟨c,u⟩,by simp[uX,B1];linarith⟩
  ⟨⟨x,v⟩,by simp[uX,B1];linarith⟩
 intro s y;exact k s y.1.1 y.1.2 (by have:=y.2;simp[uX,B1] at this;linarith)
lemma Kw{x:C}(u:0<x)(y:x<=1/2):∃K:C,1<=K/\∀t:C,1<=|t|->(∀ e:l Z 1,∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖Xi e s‖<=K*(|t|+2)^(2*x))/\(∀s:Z,1<=s.re->s.im=t->‖s‖+2<=4*(|t|+2)->‖deriv u1 s‖<=K*(|t|+2)^(2*x)):=by
 obtain⟨K₀,Q,c⟩:=DQ u y;obtain⟨K₁,n,d⟩:=Ku u y;let K:=K₀*3^(2*x)+K₁*4^(2*x)+1;have m:0<K₀:=by linarith
 have i:0<K₁:=by linarith
 have a:1<=K:=by dsimp[K];linarith[show 0<K₀*3^(2*x) by positivity,show 0<K₁*4^(2*x) by positivity]
 refine⟨K,a,?_⟩;intro t k;have S:1<=(|t|+2)^(2*x):=Xn (by linarith[j0 t]) (by positivity);constructor
 ·intro e s r j
  have v:=(c 1 e t).1 s r j;norm_num only[eF,show(1:C)+2=3 by norm_num] at v
  rw[XG (by norm_num) (by positivity)] at v;apply v.trans;have w:K₀*3^(2*x)<=K:=by dsimp[K];linarith[show 0<K₁*4^(2*x) by positivity]
  convert kx w (by positivity:0<=(|t|+2)^(2*x)) using 1;ring
 ·intro s r z j
  have q:s≠1:=by intro h;simp[h] at z;rw[<-z] at k;norm_num at k
  have p:=(d s (by linarith)).2;have f:1<=‖s-1‖:=by have h:=YC (s-1);simp only[MA,Fj,uD,z] at h;exact k.trans h
  have g:‖(1:Z)/(s-1)^2‖<=1:=by simp only[qS,qb,qe];exact WC (qm f) (by positivity)
  rw[Mi (by linarith) q];apply(qf _ _).trans;have b:=YG (by positivity:0<=‖s‖+2) j (by positivity:0<=2*x)
  rw[XG (by norm_num) (by positivity)] at b;have w:K₁*4^(2*x)+1<=K:=by dsimp[K];linarith[show 0<K₀*3^(2*x) by positivity]
  calc
   _<=K₁*(‖s‖+2)^(2*x)+1:=jJ p g
   _<=(K₁*4^(2*x))*(|t|+2)^(2*x)+(|t|+2)^(2*x):=by nlinarith
   _=(K₁*4^(2*x)+1)*(|t|+2)^(2*x):=by ring
   _<=_:=kx w (by positivity)
lemma Mk{t K P:C}(b:1<=|t|)(n:1<=K)(m:1<=P) (h:∀ X:l Z 1,∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖Xi X s‖<=K*P) (g:∀s:Z,1<=s.re->s.im=t->‖s‖+2<=4*(|t|+2)->‖deriv u1 s‖<=K*P):(1/(512*K^7))/P^7<=‖u1 (1+I*t)‖:=by
 have V:0<K:=by linarith
 have A:0<P:=by linarith
 have q:1<=K*P:=Br n m
 have r:1/(256*(K*P)^6*(2*K*P))<=‖u1 (1+I*t)‖:=by
  apply Km (qa _) q (by linarith);intro δ x y;have p:‖(1:Z)+I*t‖+2<=4*(|t|+2):=by simpa using Xc (t:=t) (u:=t) (x:=0) kk QT (by linarith[j0 t])
  have k:=Xc x.le y (t:=t) (u:=t) (by linarith[j0 t])
  have a:‖wx 1 (1+δ)‖<=2*(K*P)/δ:=by
   have c:‖(1:Z)+δ‖+2<=4*(|t|+2):=by simpa using Xc x.le y (t:=t) (u:=0) (by simp)
   have d:=h 1 (1+δ) (by simp;linarith) c
   have e:=AX (1:l Z 1) (s:=1+δ) (by simp;linarith)
   have v:‖(1:Z)+δ-1‖=δ:=by simp[bM,en,jH x]
   rw[v] at e
   change ‖uR (1:l Z 1) (1+δ)‖<=_;apply(e.trans (jJ d kk)).trans;apply(kh x).mpr;have g:=A5 (by positivity:0<=K*P) y;field_simp;nlinarith
  have F:‖u1 (1+δ+I*t)‖<=‖u1 (1+I*t)‖+(K*P)*δ:=by
   have Q (s:Z) (_hs:1<=s.re) (j:s.im=t):AW Z u1 s:=by apply Wy;intro R;simp[R] at j;rw[<-j] at b;norm_num at b
   have S:=Jp Q g (z:=1+δ+I*t) (w:=1+I*t) (by simp;linarith) (by simp) (by simp) (by simp) k p
   have v:‖(1:Z)+δ+I*t-(1+I*t)‖=δ:=by rw[show(1:Z)+δ+I*t-(1+I*t)=(δ:Z) by ring,bM,en,jH x]
   rw[v] at S;have r:=qR (u1 (1+δ+I*t)-u1 (1+I*t)) (u1 (1+I*t));rw[u4] at r;linarith
  have B:‖u1 (1+δ+2*I*t)‖<=2*K*P:=by
   have c:‖(1:Z)+δ+2*I*t‖+2<=4*(|t|+2):=by
    simpa only[show I*((2*t:C):Z)=2*I*t by push_cast;ring] using
     Xc x.le y (t:=t) (u:=2*t) (by rw[ho];norm_num)
   have e:=AX (1:l Z 1) (s:=1+δ+2*I*t) (by simp;linarith)
   rw[wv] at e
   have d:=h 1 (1+δ+2*I*t) (by simp;linarith) c;have v:1<=‖(1:Z)+δ+2*I*t-1‖:=by have i:=YC ((1:Z)+δ+2*I*t-1);simp[ho] at i;linarith
   have E:1/‖(1:Z)+δ+2*I*t-1‖<=1:=WC v (qa _);linarith
  have f:=(1:l Z 1).norm_LFunction_product_ge_one x t
  simp only[qp,wv,qT,qe] at f;have H:‖u1 (1+δ)‖<=2*(K*P)/δ:=by simpa only[wx,wv] using a
  exact f.trans (by gcongr)
 convert r using 1;field_simp;ring
lemma Mj{x:C}(g:0<x)(e:x<=1):∃c:C,0< c/\∀t:C,1<=|t|->c*(|t|+2)^(-x)<=‖u1 (1+I*t)‖:=by
 obtain⟨K,d,j⟩:=Kw (by linarith:0<x/14) (by linarith:x/14<=1/2);let b:0<K:=by linarith
 refine⟨1/(512*K^7),by positivity,?_⟩
 intro t v;let P:C:=(|t|+2)^(x/7);let f:1<=P:=Xn (by linarith[j0 t]) (by positivity);let w:2*(x/14)=x/7:=by ring
 let k:=Mk v d f (λh s u z=>by simpa[w] using(j t v).1 h s u z) (λs u y z=>by simpa[w] using(j t v).2 s u y z)
 let r:P^7=(|t|+2)^x:=by dsimp[P];rw[<-AH (by positivity:0<=|t|+2)];congr 1;norm_num
 rw[r] at k;simpa[eu (by positivity:0<=|t|+2),jq] using k
lemma Mm{t c K P δ:C}(h:1<=|t|)(m:0<c)(f:1<=K)(g:1<=P) (j:0<=δ)(x:δ<=1) (X:∀ H:l Z 1,∀s:Z,1<=s.re->‖s‖+2<=4*(|t|+2)->‖Xi H s‖<=K*P) (i:∀s:Z,1<=s.re->s.im=t->‖s‖+2<=4*(|t|+2)->‖deriv u1 s‖<=K*P)
 (R:c/P<=‖u1 (1+I*t)‖):(c/(4*K^2))/P^3<=‖u1 (1+δ+I*t)‖:=by
 let E:0<K:=by linarith
 let F:0<P:=by linarith
 by_cases e:δ<=c/(2*K*P^2)
 ·let p:‖(1:Z)+I*t‖+2<=4*(|t|+2):=by
   simpa using Xc (t:=t) (u:=t) (x:=0) kk QT (by linarith[j0 t])
  let v:=Xc j x (t:=t) (u:=t) (by linarith[j0 t])
  have S (s:Z) (_hs:1<=s.re) (y:s.im=t):AW Z u1 s:=by apply Wy;intro A;simp[A] at y;rw[<-y] at h;norm_num at h
  let r:=Jp S i (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp;linarith) (by simp) (by simp) p v
  let n:‖(1:Z)+I*t-(1+δ+I*t)‖=δ:=by rw[show(1:Z)+I*t-(1+δ+I*t)=-(δ:Z) by ring,qY,bM,en,j1 j]
  rw[n] at r
  let B:‖u1 (1+I*t)-u1 (1+δ+I*t)‖<=c/(2*P):=by
   apply r.trans
   calc
    K*P*δ<=K*P*(c/(2*K*P^2)):=kw e (by positivity)
    _=_:=by field_simp
  let b:=qR (u1 (1+I*t)-u1 (1+δ+I*t)) (u1 (1+δ+I*t));rw[u4] at b
  let q:c/(2*P)<=‖u1 (1+δ+I*t)‖:=by
   let Q:c/P=2*(c/(2*P)):=by ring
   rw[Q] at R;linarith
  apply kl ?_ q;rw[DY];apply YR m.le (by positivity);let a:P<=P^3:=by simpa using qr g (show(1:o)<=3 by norm_num)
  let V:1<=K^2:=qm f;nlinarith[kw a (show(0:C)<=4*K^2 by positivity)]
 ·let k:0<δ:=(by positivity:0<c/(2*K*P^2)).trans (kn e)
  let d:=FW (1:l Z 1) f g k x X;rw[wv] at d;apply kl ?_ d
  calc
   (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp;norm_num
   _<=δ/(2*K*P):=js (JF e) (by positivity)
lemma Ml{x:C}(i:0<x)(f:x<=1):∃c:C,0<c/\∀ y t:C,1<=y->y<=2->1<=|t|->c*(|t|+2)^(-x)<=‖u1 (y+I*t)‖:=by
 obtain⟨K,q,r⟩:=Kw (by linarith:0<x/6) (by linarith:x/6<=1/2);obtain⟨c,n,m⟩:=Mj (by linarith:0<x/3) (by linarith:x/3<=1);let R:0<K:=by linarith
 refine⟨c/(4*K^2),by positivity,?_⟩;intro y t Q g u;let X:C:=(|t|+2);let P:C:=X^(x/3);let p:1<=X:=by dsimp[X];linarith[j0 t]
 let v:0<X:=by linarith
 let a:1<=P:=Xn p (by positivity);let e:2*(x/6)=x/3:=by ring
 let h:c/P<=‖u1 (1+I*t)‖:=by let d:=m t u;change c*X^(-(x/3))<=_ at d;change c/X^(x/3)<=_;simpa[eu v.le,jq] using d
 let w:=Mm u n q a (δ:=y-1) (by linarith) (by linarith) (λS s z k=>by simpa[e] using(r t u).1 S s z k) (λs z j k=>by simpa[e] using(r t u).2 s z j k) h
 let b:P^3=X^x:=by dsimp[P];rw[<-AH v.le];congr 1;norm_num
 rw[b] at w;let z:(1:Z)+((y-1:C):Z)+I*t=(y:Z)+I*t:=by push_cast;ring
 rw[z] at w;change(c/(4*K^2))*X^(-x)<=_;simpa[eu v.le,jq] using w
lemma HH{s:Z}(x:0< s.re):deriv (Zx (1:l Z 1)) s=Q0 s+(s-1)*deriv Q0 s:=by
 let y:Zx (1:l Z 1)=ᶠ[𝓝 s] (λz=>(z-1)*Q0 z+1):=by
  filter_upwards[(continuous_re.tendsto s).eventually (Bn x)] with z v
  simpa[Zx,kf] using JX v
 let u:=(((hasDerivAt_id s).sub_const 1).mul (Do x).hasDerivAt).add_const 1;rw[y.deriv_eq];simpa[id_eq,qn,Pi.mul_apply] using u.deriv
lemma HI{x:C}(j:0<x)(y:x<=1):∃K:C,0<K/\∀s:Z,1-x/4<=s.re->‖deriv (Zx (1:l Z 1)) s‖<=K*(‖s‖+2)*(‖s‖+2)^x:=by
 obtain⟨K,k,u⟩:=Ku (by linarith:0<x/2) (by linarith:x/2<=1/2);let z:0<K:=by linarith
 refine⟨K,z,?_⟩
 intro s e;obtain⟨w,v⟩:=u s (by linarith);rw[show 2*(x/2)=x by ring] at w v;rw[HH (by linarith)];let t:‖s-1‖<=‖s‖+1:=by simpa using qf s 1
 calc
  _<=‖Q0 s‖+‖s-1‖*‖deriv Q0 s‖:=by apply(qR _ _).trans_eq;rw[qT]
  _<=K*(‖s‖+2)^x+(‖s‖+1)*(K*(‖s‖+2)^x):=by gcongr
  _=_:=by ring
lemma HK{y:C}(j:0<y)(k:y<=1):∃c:C,0< c/\∀ w t:C,1<=w->w<=2->c*(|t|+2)/((|t|+2)^y)<=‖Zx (1:l Z 1) (w+I*t)‖:=by
 obtain⟨c₀,Ea,T⟩:=Ml j k
 let F:=Zx (1:l Z 1);let S:hW Z:=(λp:C×C=>(p.1:Z)+I*p.2) '' (pv 1 2×ˢ pv (-1) 1);let V:IsCompact S:=(ke.prod ke).image (by fun_prop)
 have b (z:Z):z∈S↔1<=z.re/\z.re<=2/\|z.im|<=1:=by
  constructor
  ·rintro⟨⟨u,v⟩,⟨U,P⟩,rfl⟩
   simpa[hm,and_assoc] using And.intro U P
  ·rintro⟨Q,a,i⟩
   refine⟨(z.re,z.im),⟨⟨Q,a⟩,hm.mp i⟩,?_⟩;simpa[kt] using MC z
 let h:UB (λz=>(F z)⁻¹) S:=by
  intro z g
  exact(((EM 1).continuous.continuousAt).inv₀ (EN 1 ((b z).mp g).1)).continuousWithinAt
 obtain⟨M,H⟩:=V.exists_bound_of_continuousOn h
 let D:=kp M 1;let A:0<D:=km uK (kj _ _);let c:=Xk (c₀/3) (1/(3*D));let h:0< c:=by dsimp[c];positivity
 refine⟨c,h,?_⟩;intro w t e x;let z:Z:=(w:Z)+I*t;let g:1<=z.re:=by simpa[z] using e
 let E:1<=|t|+2:=by linarith[j0 t]
 let B:1<=(|t|+2)^y:=Xn E j.le;by_cases f:1<=|t|
 ·let R:z≠1:=by intro s;let d:=jk Ď s;simp[z] at d;simp[d] at f;norm_num at f
  let K:F z=(z-1)*u1 z:=by simp[F,Zx,kf,ws,BA R,wx,wv]
  let X:(|t|+2)/3<=‖z-1‖:=by let d:=YC (z-1);simp[z] at d;linarith
  let r:=T w t e x f;rw[eu (by positivity:0<=|t|+2),<-jq] at r;change c*(|t|+2)/(|t|+2)^y<=‖F z‖;rw[K,qT]
  calc
   _<=(c₀/3)*(|t|+2)/(|t|+2)^y:=js (kx (Xz _ _) (by positivity)) (by positivity)
   _=((|t|+2)/3)*(c₀/(|t|+2)^y):=by ring
   _<=_:=kv X r (by positivity) (qa _)
 ·let n:|t|<=1:=JF f
  let m:z∈S:=(b z).mpr ⟨g,by simpa[z] using x,by simpa[z] using n⟩;let q:=(H z m).trans (ki M 1)
  let N:0<‖F z‖:=qc.mpr (EN 1 g);rw[norm_inv,inv_eq_one_div] at q;let r:1/D<=‖F z‖:=by apply(jx A).mpr;let s:=(jx N).mp q;nlinarith
  change c*(|t|+2)/(|t|+2)^y<=‖F z‖;apply kl ?_ r
  calc
   _<=c*(|t|+2):=jz (by positivity) B
   _<=(1/(3*D))*3:=kv (Y5 _ _) (by linarith) (by positivity) (by positivity)
   _=1/D:=by ring
-- RieszBounds
def ZS(f:Z->Z)(s:Z):Z:=(-deriv f s/f s)/(s*(s+1))
lemma JR{z w:Z}{r:C}(p:1<=z.re)(a:r<=1/4) (c:w∈zo z r):w≠0/\w+1≠0/\(|z.im|+2)^2<=16*‖w‖*‖w+1‖:=by
 let q:‖w-z‖<=r:=by simpa[uX,jp] using c
 let k:=bd (z-w);rw[YH,qh] at k;let x:3/4<=w.re:=by linarith
 let u:w≠0:=by intro h;simp[h] at x;norm_num at x
 let v:w+1≠0:=by intro h;have:=jk bc h;simp at this;linarith
 let d:3/4<=‖w‖:=x.trans (bd w);let f:3/4<=‖w+1‖:=by let h:=bd (w+1);simp[bA,Ue] at h;linarith
 let g:|z.im|<=‖w‖+r:=by let y:=qR (z-w) w;rw[u4,qh] at y;linarith[YC z]
 let b:|z.im|<=‖w+1‖+r:=by let y:=qR (z-w) (w+1);rw[show z-w+(w+1)=z+1 by ring,qh] at y;let e:=YC (z+1);simp[J8x,Fj,ji] at e;linarith
 let j:|z.im|+2<=4*‖w‖:=by linarith
 let t:|z.im|+2<=4*‖w+1‖:=by linarith
 refine⟨u,v,?_⟩;let s:=kv j t (by positivity:0<=|z.im|+2) (by positivity:0<=4*‖w‖);nlinarith
lemma GH{f:Z->Z}{z:Z}{r m M:C} (d:0< r)(k:r<=1/4)(X:0< m)(e:0<=M)(g:1<=z.re) (v:∀w∈zo z r,QV Z f w) (c:∀w∈zo z r,‖deriv f w‖<=M) (R:m<=‖f z‖)(i:M*r<=m/2):(∀w∈zo z r,f w≠0)/\
  BN Z (ZS f) (ud z r)/\∀w∈zo z r,‖ZS f w‖<=(32*M/m)/(|z.im|+2)^2:=by
 let s:z∈zo z r:=Metric.mem_closedBall_self d.le
 have t (w:Z) (x:w∈zo z r):m/2<=‖f w‖:=by
  let p:=pf (λw x=>(v w x).differentiableAt) c (DW z r) x s
  let h:‖z-w‖<=r:=by simpa[uX,jp,qh] using x
  let Q:=p.trans (kw h e);let n:=qR (f z-f w) (f w);rw[u4] at n;linarith
 have j (w:Z) (x:w∈zo z r):f w≠0:=by exact qc.mp ((by positivity:0< m/2).trans_le (t w x))
 refine⟨j,?_,?_⟩
 ·apply n1
  rw[DS _ d.ne'];intro w x;obtain⟨y,u,_⟩:=JR g k x
  exact(((v w x).deriv.neg.div (v w x) (j w x)).div (BS.mul (BS.add DM)) (Aw y u)).differentiableWithinAt
 ·intro w x
  obtain⟨y,u,S⟩:=JR g k x
  let a:0<‖w‖*‖w+1‖:=q2 (qc.mpr y) (qc.mpr u);let b:‖deriv f w‖/‖f w‖<=2*M/m:=by apply(WB e (c w x) (by positivity:0< m/2) (t w x)).trans_eq;ring
  let q:1/(‖w‖*‖w+1‖)<=16/(|z.im|+2)^2:=by apply(jr a (by positivity)).mpr;nlinarith
  simp[ZS,qS,qY,qT]
  calc
   _=(‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):=by ring
   _<=(2*M/m)*(16/(|z.im|+2)^2):=kv b q (by positivity) (by positivity)
   _=_:=by ring
lemma GG{f:Z->Z}{z:Z}{r m M:C} (n:o)(y:0< r)(u:r<=1/4)(c:0< m)(j:0<=M)(g:1<=z.re) (t:∀w∈zo z r,QV Z f w) (k:∀w∈zo z r,‖deriv f w‖<=M) (e:m<=‖f z‖)(v:M*r<=m/2):
 ‖ZM n (ZS f) z‖<=((fL n):C)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
 let x:=GH y u c j g t k e v
 exact Ky n y x.2.1 (λw d=>x.2.2 w (uc d))
lemma JK{f:Z->Z}{z:Z}{P x c K d:C}(n:o) (t:1<=P)(e:0<x)(p:0< c)(a:0<K)(g:0<d) (k:d<=1/4)(v:K*d<=c/2)(s:1<=z.re) (h:∀w∈zo z (d/P^2),QV Z f w) (r:∀w∈zo z (d/P^2),‖deriv f w‖<=K*x*P) (q:c*x/P<=‖f z‖):
 ‖ZM n (ZS f) z‖<=(((fL n):C)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
 let y:0<P:=by linarith
 let u:d/P^2<=1/4:=by apply(jz g.le (qm t)).trans k
 let j:(K*x*P)*(d/P^2)<=(c*x/P)/2:=by
  calc
   _=(K*d)*x/P:=by field_simp
   _<=(c/2)*x/P:=js (kx v e.le) y.le
   _=_:=by ring
 let b:=GG n (by positivity:0<d/P^2) u (by positivity:0< c*x/P) (by positivity:0<=K*x*P) s h r q j
 apply b.trans_eq;rw[kE,pow_add,pow_mul];field_simp
lemma JS{x t d P u:C}(f:1<=x)(z:x<=2) (e:1<=P)(r:0<=d)(h:d<=1/4)(y:d<=u/4){w:Z}(c:w∈zo ((x:Z)+I*t) (d/P^2)):1-u/4<=w.re/\‖w‖+2<=3*(|t|+2):=by
 let b:d/P^2<=d:=jz r (qm e);let g:‖w-((x:Z)+I*t)‖<=d/P^2:=by simpa[uX,jp] using c
 let j:=bd (((x:Z)+I*t)-w);simp[YH,bA,bX,bI,YK,YL,bP,qD,uL,Dn,ji,qh] at j
 let k:=qR (w-((x:Z)+I*t)) ((x:Z)+I*t);rw[u4] at k;let v:=KD ((x:Z)+I*t)
 simp[bA,J8x,bX,bP,bI,Ye,YK,YL,uL,qD,qn,Dn,uJ,ji,j1 (by linarith:0<=x)] at v
 constructor <;> linarith[j0 t]
lemma H2(n:o):∃D:C,0<D/\∀(q:o) [hP q] (y:l Z q),(uM y)->y≠1->∀ u t:C,1<=u->u<=2->‖ZM n (ZS (uR y)) (u+I*t)‖<=D*((q:C)+2)^(1/2:C)*(|t|+2)^(-(3/2:C)):=by
 let x:C:=1/(4*(n+1:o));let v:0<x:=by dsimp[x];positivity
 let f:x<=1:=by
  dsimp[x];apply(jy (by positivity:0<4*((n+1:o):C))).mpr;let Q:(1:C)<=(n+1:o):=mod_cast(Us n)
  linarith
 obtain⟨c,N,M⟩:=H3 v f;obtain⟨K₀,F,T⟩:=Fz (by linarith:0<x/2) (by linarith:x/2<=1/2);let K:=K₀*3^x;let p:0<K:=by dsimp[K];positivity
 let d:=Xk (Xk (1/4) (x/4)) (c/(2*K));let i:0<d:=by dsimp[d];positivity
 let a:d<=1/4:=(Xz _ _).trans (Xz _ _);let r:d<=x/4:=(Xz _ _).trans (Y5 _ _)
 let S:K*d<=c/2:=by
  let h:=Y5 (Xk (1/4) (x/4)) (c/(2*K));change d<=c/(2*K) at h;let e:=kw h p.le;let s:K*(c/(2*K))=c/2:=by field_simp
  rwa [s] at e
 let D:=((fL n):C)*(32*K/c)/d^n;let V:0<D:=by dsimp[D];positivity
 refine⟨D,V,?_⟩;intro q _ y g k u t j z;let X:C:=((q:C)+2)*(|t|+2);let P:C:=X^x;let E:1<=X:=by dsimp[X];nlinarith[eC (α:=C) q,j0 t]
 let b:0<X:=by linarith
 let m:1<=P:=Xn E v.le;let H:c*1/P<=‖(uR y) (u+I*t)‖:=by let h:=M q y g k u t j z;change c*X^(-x)<=_ at h;simpa[q0,eu b.le,jq] using h
 let R:∀w∈zo ((u:Z)+I*t) (d/P^2),‖deriv (uR y) w‖<=K*1*P:=by
  intro w hw;obtain⟨Xt,B⟩:=JS j z m i.le a r hw;let h:=T q y k w (by linarith)
  rw[show 2*(x/2)=x by ring] at h;let Q:((q:C)+2)*(‖w‖+2)<=3*X:=by dsimp[X];nlinarith[kz (show(0:C)<=q+2 by positivity) (uC.mpr B)]
  calc
   _<=K₀*((q+2)*(‖w‖+2))^x:=h
   _<=K₀*(3*X)^x:=kw (YG (by positivity) Q v.le) F.le
   _=K*1*P:=by rw[XG (by norm_num) b.le];dsimp[K,P];ring
 let e:=JK n m uK N p i a S (by simpa using j) (λw _=>(wr k).analyticAt w) R H
 let s:x*(2*n+2:o)=1/2:=by dsimp[x];push_cast;field_simp;ring
 let A:P^(2*n+2)=X^(1/2:C):=by dsimp[P];rw[<-AH b.le,s]
 simp[J8x,bP,Ye,YK,YL,uL,qn,uJ] at e
 change ‖ZM n (ZS (uR y)) (u+I*t)‖<=D*P^(2*n+2)/(|t|+2)^2 at e
 rw[A] at e;apply e.trans_eq;dsimp[X];rw[XG (by positivity) (by positivity),eu (by positivity:0<=|t|+2)]
 let U:(|t|+2)^(1/2:C)*(|t|+2)^(3/2:C)=(|t|+2)^2:=by rw[<-ep (by positivity),show(1/2:C)+3/2=2 by norm_num];norm_num
 field_simp;rw[<-U]
-- MellinSmoothing
section
def Q3:C->Z:=(Ioc 0 1).indicator (λt=>1-(t:Z))
lemma D0{s:Z}(u:0<s.re):Fx Q3 s (1/(s*(s+1))):=by
 let y:=hasMellin_one_Ioc u;let z:=hasMellin_cpow_Ioc 1 (by simp;linarith:0<s.re+(1:Z).re);let x:=hasMellin_sub y.1 z.1;rw[y.2,z.2] at x
 let w:(λt:C=>(Ioc 0 1).indicator (λ_:C=>(1:Z)) t-(Ioc 0 1).indicator (λt:C=>(t:Z)^(1:Z)) t)=Q3:=by
  ext t;by_cases j:t∈Ioc (0:C) 1 <;> simp[Q3,j]
 rw[w] at x;let k:s≠0:=by intro h;simp[h] at u
 let e:s+1≠0:=by intro h;have:=jk bc h;simp at this;linarith
 let v:1/s-1/(s+1)=1/(s*(s+1)):=by field_simp;ring
 rwa [v] at x
lemma Kd{x:C}(z:0<x):Q3 x=(kp (1-x) 0:C):=by
 by_cases y:x<=1
 ·simp[Q3,Ux,z,y]
 ·simp[Q3,Ux,z,y,max_eq_right (by linarith:1-x<=(0:C))]
lemma ET{x:C}(u:0<x):AU Q3 x:=by
 let z:Q3=ᶠ[𝓝 x] (λx:C=>((kp (1-x) 0:C):Z)):=by
  filter_upwards[Ioi_mem_nhds u] with y v
  exact Kd v
 exact(show AU (λx:C=>((kp (1-x) 0:C):Z)) x by fun_prop).congr z.symm
lemma Ta{s:Z}(v:1<=s.re):‖1/(s*(s+1))‖<=2/(1+s.im^2):=by
 let z:1<=‖s‖:=v.trans (bd s);let u:1<=‖s+1‖:=by let h:=bd (s+1);simp at h;linarith
 let x:|s.im|<=‖s‖:=YC s;let y:|s.im|<=‖s+1‖:=by simpa using YC (s+1)
 let j:1<=‖s‖*‖s+1‖:=Br z u;let w:s.im^2<=‖s‖*‖s+1‖:=by simpa[<-sq,sq_abs] using kv x y (j0 _) (qa _)
 rw[qS,qb,qT];apply(jr (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr;nlinarith
lemma ES{x:C}(y:1<=x):VerticalIntegrable (λs:Z=>1/(s*(s+1))) x:=by
 have z (t:C):(x:Z)+(t:Z)*I≠0:=by intro h;have:=jk bc h;simp at this;linarith
 have u (t:C):(x:Z)+(t:Z)*I+1≠0:=by intro h;have:=jk bc h;simp at this;linarith
 let w:h9 (λt:C=>1/(((x:Z)+t*I)*((x:Z)+t*I+1))):=by apply h9.div jn (by fun_prop);intro t;exact Aw (z t) (u t)
 apply(integrable_inv_one_add_sq.const_mul 2).mono' w.aestronglyMeasurable
 filter_upwards[] with t
 let v:=Ta (s:=(x:Z)+t*I) (by simpa using y);simpa[J8x,bP,Ye,YK,qD,bX,YL,q0,ji,uJ,jq] using v
lemma Tb{z x:C}(u:1<=z)(w:0<x):ZX z (λs:Z=>1/(s*(s+1))) x=Q3 x:=by
 let y:(0:C)<z:=by linarith
 have v (t:C):Av Q3 (z+t*I)=1/((z+t*I)*(z+t*I+1)):=(D0 (by simpa using y)).2
 let j:VerticalIntegrable (Av Q3) z:=by unfold VerticalIntegrable;simp_rw[v];exact ES u
 rw[<-GO z Q3 w (D0 (by simpa using y)).1 j (ET w)]
 simp[ZX,v]
lemma HJ(n:o):∃D:C,0<D/\∀ u t:C,1<=u->u<=2->‖ZM n (ZS (Zx (1:l Z 1))) (u+I*t)‖<=D*(|t|+2)^(-(3/2:C)):=by
 let x:C:=1/(4*(n+1:o));let v:0<x:=by dsimp[x];positivity
 let y:x<=1:=by
  dsimp[x];apply(jy (by positivity:0<4*((n+1:o):C))).mpr;let N:(1:C)<=(n+1:o):=mod_cast(Us n)
  linarith
 obtain⟨c,H,F⟩:=HK v y;obtain⟨K₀,E,A⟩:=HI v y;let K:=3*K₀*3^x;let b:0<K:=by dsimp[K];positivity
 let d:=Xk (Xk (1/4) (x/4)) (c/(2*K));let s:0<d:=by dsimp[d];positivity
 let g:d<=1/4:=(Xz _ _).trans (Xz _ _);let e:d<=x/4:=(Xz _ _).trans (Y5 _ _)
 let a:K*d<=c/2:=by
  let h:=Y5 (Xk (1/4) (x/4)) (c/(2*K));change d<=c/(2*K) at h;let k:=kw h b.le;let r:K*(c/(2*K))=c/2:=by field_simp
  rwa [r] at k
 let D:=((fL n):C)*(32*K/c)/d^n;let S:0<D:=by dsimp[D];positivity
 refine⟨D,S,?_⟩;intro u t j z;let X:C:=(|t|+2);let P:C:=X^x;let R:1<=X:=by dsimp[X];linarith[j0 t]
 let f:0<X:=by linarith
 let q:1<=P:=Xn R v.le;let i:c*(|t|+2)/P<=‖Zx (1:l Z 1) (u+I*t)‖:=F u t j z
 let p:∀w∈zo ((u:Z)+I*t) (d/P^2),‖deriv (Zx (1:l Z 1)) w‖<=K*(|t|+2)*P:=by
  intro w V;obtain⟨Q,T⟩:=JS j z q s.le g e V;let h:=A w Q
  calc
   _<=K₀*(‖w‖+2)*(‖w‖+2)^x:=h
   _<=K₀*(3*X)*(3*X)^x:=by gcongr
   _=K*(|t|+2)*P:=by rw[XG (by norm_num) f.le];dsimp[K,P,X];ring
 let k:=JK n q (by positivity:0 < |t|+2) H b s g a (by simpa using j) (λw _=>(EM (1:l Z 1)).analyticAt w) p i
 let r:x*(2*n+2:o)=1/2:=by dsimp[x];push_cast;field_simp;ring
 let m:P^(2*n+2)=X^(1/2:C):=by dsimp[P];rw[<-AH f.le,r]
 simp[J8x,bP,Ye,YK,YL,uL,qn,uJ] at k
 change ‖ZM n (ZS (Zx (1:l Z 1))) (u+I*t)‖<=D*P^(2*n+2)/(|t|+2)^2 at k;rw[m] at k;apply k.trans_eq;dsimp[X]
 rw[eu (by positivity:0<=|t|+2)];let B:(|t|+2)^(1/2:C)*(|t|+2)^(3/2:C)=(|t|+2)^2:=by rw[<-ep (by positivity),show(1/2:C)+3/2=2 by norm_num];norm_num
 field_simp;rw[<-B]
lemma HA(n:o):∃D:C,0<D/\∀(q:o) [hP q] (u:l Z q),(uM u)->∀ z t:C,1<=z->z<=2->‖ZM n (ZS (Zx u)) (z+I*t)‖<=D*((q:C)+2)^(1/2:C)*(|t|+2)^(-(3/2:C)):=by
 obtain⟨D₀,k,r⟩:=H2 n;obtain⟨D₁,g,c⟩:=HJ n
 refine⟨kp D₀ D₁,km k (ki _ _),?_⟩;intro q _ u y z t v x;have f:1<=((q:C)+2)^(1/2:C):=Xn (by linarith[eC (α:=C) q]) (by norm_num);by_cases w:u=1
 ·subst u
  have h:q=1:=by simpa[uM,uV] using y.symm
  subst q;have e:1<=((1:C)+2)^(1/2:C):=by simpa only[eF] using f
  have j:=c z t v x;apply j.trans
  have d:D₁<=kp D₀ D₁*((1:C)+2)^(1/2:C):=by
   calc
    D₁<=kp D₀ D₁:=kj _ _
    _<=_:=le_mul_of_one_le_right (kl k.le (ki _ _)) e
  simpa only[eF] using kx d (by positivity:0<=(|t|+2)^(-(3/2:C)))
 ·have j:=r q u y w z t v x
  simp only[Zx,w,ite_false];apply j.trans;exact kx (kx (ki _ _) (by positivity)) (by positivity)
lemma JJ{q:o}[hP q](y:l Z q){s:Z}(x:1<=s.re):QV Z (ZS (Zx y)) s:=by
 let z:s≠0:=by intro h;simp[h] at x;norm_num at x
 let u:s+1≠0:=by intro h;let v:=jk bc h;simp at v;linarith
 exact(Hl y (EN y x)).div (BS.mul (BS.add DM)) (Aw z u)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma UQ{f:Z->Z}{z:Z}(h:QV Z f z)(n:o):QV Z (ZM n f) z:=by
 induction n with
 | zero=>simpa using h
 | succ n ih=>rw[JE];exact ih.deriv
lemma M8{f:Z->Z}{z a:Z} (x:∀t:C,QV Z f (z+a*t)):ZE C ⊤ (λt:C=>f (z+a*t)):=by
 rw[contDiff_iff_contDiffAt];intro t;let y:ContDiffAt C ⊤ (λt:C=>(t:Z)) t:=bN.contDiff.contDiffAt
 exact((x t).contDiffAt.restrict_scalars C).comp t (Wr.add (Wr.mul y))
lemma M9{f:Z->Z}{z a:Z} (y:∀t:C,QV Z f (z+a*t))(n:o):ZM n (λt:C=>f (z+a*t)) =λt:C=>a^n*ZM n f (z+a*t):=by
 induction n with
 | zero=>ext t;simp
 | succ n ih=>
  rw[JE,ih]
  funext t;let ha:HasDerivAt (λt:C=>z+a*t) a t:=by convert (((hasDerivAt_id (t:Z)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
  let x:=((UQ (y t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n);rw[JE];simpa[dr,qy,ks,kt,ky] using x.deriv
def XW(t:C):C:=(1+|t|)^(-(3/2:C))
lemma FZ:ds XW:=by
 change ds (λt:C=>(1+|t|)^(-(3/2:C)))
 simpa[en] using (integrable_one_add_norm (E:=C) (by norm_num:(Module.finrank C C:C)<3/2))
lemma JD{g:C->Z}{M:C}(y:h9 g)(x:∀t,‖g t‖<=M*XW t):ds g:=by
 exact(FZ.const_mul M).mono' y.aestronglyMeasurable (Filter.Eventually.of_forall x)
lemma GC{g:C->Z}{M:C}(y:h9 g) (x:∀t,‖g t‖<=M*XW t):∫t,‖g t‖<=M*(∫t,XW t):=by
 rw[<-dv]
 exact integral_mono (JD y x).norm (FZ.const_mul M) x
lemma WW{g:C->Z}(r:ZE C ⊤ g) (c:∀n:o,ds (ZM n g))(n:o){M u:C} (j:(∫t,‖ZM n g t‖)<=M)(v:0 < |u|):‖𝓕⁻ g u‖<=M/|u|^n:=by
 have e:=jl (Ŕ (N:=⊤) (r.of_le le_top) (λn _=>c n) (n:=n) (by simp)) (-u)
 have z:=VectorFourier.norm_fourierIntegral_le_integral_norm Ŗ volume (innerₗ C) (ZM n g) (-u)
 change ‖𝓕 (ZM n g) (-u)‖<=_ at z;have x:=z.trans j;rw[e,norm_smul,qe] at x;have k:‖(2:Z)*np*I*(-u)‖=2*np*|u|:=by simp[bM,en,jH BK]
 simp only[Ă] at x;rw[k] at x;rw[ŕ];apply(kh (qx v n)).mpr;have y:(1:C)<=2*np:=by linarith[ŋ]
 have w:|u|^n<=(2*np*|u|)^n:=by gcongr;exact le_mul_of_one_le_left v.le y
 nlinarith[kx w (qa (𝓕 g (-u)))]
lemma GN(y:C)(f:Z->Z)(a:Z)(x:C):ZX y (λs=>a*f s) x=a*ZX y f x:=by
 simp[ZX,u2,be,ky,dv,ks]
lemma GP{v y:C}(z:1<=v)(u:0<y) (a:o->Z)(n:o):ZX v (λs=>uy a s n/(s*(s+1))) y=if n=0 then 0 else a n*Q3 ((n:C)*y):=by
 by_cases x:n=0
 ·simp[x,ZX]
 rw[kX x];have w:=Tb z (q2 (Nat.cast_pos.mpr (eS x)) u)
 rw[<-w];simp only[ZX,p0 x,u2,be];rw[ky (a n) ((1/(2*π):C):Z)];congr 1;rw[<-dv];apply du
 filter_upwards[] with t
 rw[bQ,Č (eC n) u.le];simp only[bS,ė];ring
lemma Ke{x y:C}(z:0<y)(a:o->Z)(n:o)(t:C):‖(y:Z)^(-((x:Z)+t*I))*(uy a ((x:Z)+t*I) n/(((x:Z)+t*I)*((x:Z)+t*I+1)))‖=(y^(-x)*‖uy a (x:Z) n‖)*‖1/(((x:Z)+t*I)*((x:Z)+t*I+1))‖:=by
 simp only[qT,qS,qb,AF z,bJ,bA,bX,bI,bP,YK,YL,qD,uL,Dn,ji,Zk.norm_term_eq]
 ring
lemma Te{x y:C}(v:1<=x)(u:0<y) (a:o->Z)(k:Yg a (x:Z)):(∀n:o,ds (λt:C=>(y:Z)^(-((x:Z)+t*I))*(uy a ((x:Z)+t*I) n/(((x:Z)+t*I)*((x:Z)+t*I+1)))))/\hf (λn:o=>∫t:C,‖(y:Z)^(-((x:Z)+t*I))*
  (uy a ((x:Z)+t*I) n/(((x:Z)+t*I)*((x:Z)+t*I+1)))‖):=by
 have e (n:o):h9 (λt:C=>(y:Z)^(-((x:Z)+t*I))*(uy a ((x:Z)+t*I) n/(((x:Z)+t*I)*((x:Z)+t*I+1)))):=by
  have d (t:C):(x:Z)+t*I≠0:=by intro hh;have:=jk bc hh;simp at this;linarith
  have w (t:C):(x:Z)+t*I+1≠0:=by intro hh;have:=jk bc hh;simp at this;linarith
  let r:h9 (λt:C=>((x:Z)+t*I)*((x:Z)+t*I+1)):=by fun_prop
  let c:h9 (λt:C=>-((x:Z)+t*I)):=by fun_prop
  apply(c.const_cpow (.inl (Complex.ofReal_ne_zero.mpr u.ne'))).mul;apply h9.div _ r (λt=>Aw (d t) (w t));by_cases z:n=0
  ·simpa[z] using(jn:h9 (λ_t:C=>(0:Z)))
  ·simp[p0 z]
   apply jn.div
   ·exact(show h9 (λt:C=>(x:Z)+t*I) by fun_prop).const_cpow
     (.inl (Ui.mpr z))
   ·intro t;exact Ę.mpr (.inl (Ui.mpr z))
 have j (n:o):ds (λt:C=>‖(y:Z)^(-((x:Z)+t*I))*(uy a ((x:Z)+t*I) n/(((x:Z)+t*I)*((x:Z)+t*I+1)))‖):=by
  simp_rw[Ke u];exact(ES v).norm.const_mul _
 refine⟨λn=>(integrable_norm_iff (e n).aestronglyMeasurable).mp (j n),?_⟩
 simp_rw[Ke u,dv];exact(k.norm.mul_left (y^(-x))).mul_right _
lemma GK{z y:C}(x:1<=z)(u:0<y) (a:o->Z)(v:Yg a (z:Z)):ZX z (λs=>Zk a s/(s*(s+1))) y= ∑' n:o,if n=0 then 0 else a n*Q3 ((n:C)*y):=by
 obtain⟨j,k⟩:=Te x u a v;have w:=integral_tsum_of_summable_integral_norm j k
 simp only[ZX,u2,be];simp only[Zk,<-tsum_div_const,<-uH];rw[<-w,<-uH];apply tsum_congr;intro n;exact GP x u a n
def Y8(a:o->Z)(x:C):Z:=∑n∈bk 0 ⌊x⌋₊,a n*(1-(n:Z)/(x:Z))
lemma Tc{x:C}(z:0<x)(a:o->Z):(∑' n:o,if n=0 then 0 else a n*Q3 ((n:C)*(1/x)))=Y8 a x:=by
 rw[tsum_eq_sum (s:=bk 0 ⌊x⌋₊)]
 ·apply dU rfl
  intro n w;obtain⟨y,u⟩:=bx.mp w;let e:(0:C)<n:=mod_cast y
  let t:(n:C)<=x:=(eN z.le).mp u;let j:0<(n:C)*(1/x):=q2 e (ql.mpr z);let v:(n:C)*(1/x)<=1:=by rw[q1];exact(jy z).mpr t
  rw[kX (by omega:n≠0),Q3,hW.indicator_of_mem (show(n:C)*(1/x)∈Ioc (0:C) 1 from ⟨j,v⟩)]
  push_cast;ring
 ·intro n w
  by_cases y:n=0
  ·simp[y]
  let u:x<(n:C):=by
   let k:¬n<=⌊x⌋₊:=by intro h;exact w (bx.mpr ⟨eS y,h⟩)
   exact kn (λh=>k ((eN z.le).mpr h))
  let v:¬(n:C)*(1/x)<=1:=by rw[q1];exact not_le.mpr ((lt_div_iff₀ z).mpr (by simpa using u))
  rw[kX y,Q3,hW.indicator_of_notMem (show(n:C)*(1/x)∉Ioc (0:C) 1 from λh=>v h.2),qD]
lemma Td{z x:C}(y:1<=z)(u:0<x) (a:o->Z)(v:Yg a (z:Z)):ZX z (λs=>Zk a s/(s*(s+1))) (1/x)=Y8 a x:=by
 rw[GK y (ql.mpr u) a v,Tc u]
def XN(y:C):Z:=(1/2:Z)*((y:Z)^(-1:Z)*Q3 y-Q3 y)
lemma Jk{s:Z}(v:1<s.re):Fx XN s (1/((s-1)*s*(s+1))):=by
 let z:=D0 (s:=s) (by linarith);let u:=D0 (s:=s+(-1)) (by simp;linarith);let j:UL (λt:C=>(t:Z)^(-1:Z) • Q3 t) s:=UL.cpow_smul.mpr u.1
 let c:=mellin_cpow_smul Q3 s (-1);let y:=hasMellin_sub j z.1;rw[c,u.2,z.2] at y;let x:=hasMellin_const_smul y.1 (1/2:Z);rw[y.2] at x
 let r:(1/2:Z) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=1/((s-1)*s*(s+1)):=by
  let k:s≠0:=by intro h;simp[h] at v;norm_num at v
  let e:s-1≠0:=by intro h;have:=jk bc h;simp at this;linarith
  let w:s+1≠0:=by intro h;have:=jk bc h;simp at this;linarith
  rw[show s+-1+1=s by ring,<-u5];simp[u2];field_simp[k,e,w];ring
 rw[r] at x;change Fx (λt:C=>(1/2:Z)*((t:Z)^(-1:Z)*Q3 t-Q3 t)) s _;simpa[u2] using x
lemma H8{y:C}(x:0<y):AU XN y:=by
 apply Ws.mul;apply AU.sub _ (ET x)
 apply AU.mul _ (ET x);simp[KM];let z:AU (λt:C=>(t:Z)) y:=bB.continuousAt;exact z.inv₀ (Complex.ofReal_ne_zero.mpr x.ne')
lemma JY{x:C}(y:1<x):VerticalIntegrable (λs:Z=>1/((s-1)*s*(s+1))) x:=by
 have w (t:C):((x:Z)+t*I-1)*((x:Z)+t*I)*((x:Z)+t*I+1)≠0:=by
  apply Aw
  ·apply Aw
   ·intro h;have:=jk bc h;simp at this;linarith
   ·intro h;have:=jk bc h;simp at this;linarith
  ·intro h;have:=jk bc h;simp at this;linarith
 let u:h9 (λt:C=>1/(((x:Z)+t*I-1)*((x:Z)+t*I)*((x:Z)+t*I+1))):=jn.div (by fun_prop) w
 apply((ES y.le).norm.const_mul (1/(x-1))).mono'
  u.aestronglyMeasurable
 filter_upwards[] with t
 rw[qS,qb,qT,qT];let z:x-1<=‖(x:Z)+t*I-1‖:=by simpa using bd ((x:Z)+t*I-1)
 let j:0<‖(x:Z)+t*I-1‖:=km (by linarith) z;let v:1/‖(x:Z)+t*I-1‖<=1/(x-1):=qk (by linarith) z
 simpa[qS,qb,qT,jq,mul_inv_rev,norm_inv,ks,kt,ky,qn,q0]
  using kx v (qa (1/(((x:Z)+t*I)*((x:Z)+t*I+1))))
lemma Ha{x y:C}(z:1<x)(v:0<y):ZX x (λs:Z=>1/((s-1)*s*(s+1))) y=XN y:=by
 have u (t:C):Av XN (x+t*I)=1/((x+t*I-1)*(x+t*I)*(x+t*I+1)):=(Jk (by simpa using z)).2
 let w:VerticalIntegrable (Av XN) x:=by unfold VerticalIntegrable;simp_rw[u];exact JY z
 rw[<-GO x XN v (Jk (by simpa using z)).1 w (H8 v)]
 simp[ZX,u]
lemma H9{x:C}(z:1<=x):XN (1/x)=((x/2-1+1/(2*x):C):Z):=by
 let y:0<x:=by linarith
 let u:0<1/x:=ql.mpr y;let v:1/x<=1:=(jy y).mpr z;rw[XN,Kd u,max_eq_left (by linarith:0<=1-1/x)];simp[KM,bO,bV,inv_div,div_one,ba,Ą,bQ,KK]
 let w:(x:Z)≠0:=Complex.ofReal_ne_zero.mpr y.ne';field_simp;ring
lemma JN{x y:C}(u:0<y){f:Z->Z} (z:VerticalIntegrable f x):ds (λt:C=>(y:Z)^(-((x:Z)+t*I))*f ((x:Z)+t*I)):=by
 let w:h9 (λt:C=>-((x:Z)+t*I)):=by fun_prop
 let v:=w.const_cpow (.inl (Complex.ofReal_ne_zero.mpr u.ne'))
 apply(z.norm.const_mul (y^(-x))).mono' (v.aestronglyMeasurable.mul z.aestronglyMeasurable)
 filter_upwards[] with t
 change ‖(y:Z)^(-((x:Z)+t*I))*f ((x:Z)+t*I)‖<=y^(-x)*‖f ((x:Z)+t*I)‖
 simp[qT,AF u,bJ,bA,bX,bI,bP,YK,YL,qD,uL,Dn,ji,EI]
lemma GM{x y:C}(z:0<y){f g:Z->Z} (u:VerticalIntegrable f x)(v:VerticalIntegrable g x):ZX x (λs=>f s+g s) y=ZX x f y+ZX x g y:=by
 simp only[ZX,u2,be,JO];rw[integral_add (JN z u) (JN z v),JO]
open scoped FourierTransform
end
-- RieszDecay
section
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
def Xy{q:o}[hP q](y:l Z q) (x t:C):Z:=ZS (Zx y) (x+2*π*t*I)
lemma JH{q:o}[hP q](z:l Z q){y:C}(x:1<=y):ZE C ⊤ (Xy z y):=by
 let h:∀t:C,QV Z (ZS (Zx z)) ((y:Z)+(2*π*I)*(t:Z)):=by intro t;apply JJ;simpa using x
 convert M8 h using 1;ext t;dsimp[Xy];congr 1;ring
lemma GF{q:o}[hP q](y:l Z q){x:C}(z:1<=x)(n:o)(t:C):ZM n (Xy y x) t=((2:Z)*π*I)^n*ZM n (ZS (Zx y)) (x+2*π*t*I):=by
 let h:∀t:C,QV Z (ZS (Zx y)) ((x:Z)+(2*π*I)*(t:Z)):=by intro t;apply JJ;simpa using z
 let u:Xy y x=(λt:C=>ZS (Zx y) ((x:Z)+(2*π*I)*(t:Z))):=by ext t;dsimp[Xy];congr 1;ring
 simpa[u,ks,kt,ky] using jl (M9 h n) t
lemma JG(n:o):∃D:C,0<D/\∀(q:o) [hP q] (u:l Z q),(uM u)->∀ x t:C,1<=x->x<=2->‖ZM n (Xy u x) t‖<=(D*((q:C)+2)^(1/2:C))*XW t:=by
 obtain⟨D,e,v⟩:=HA n;refine⟨(2*π)^n*D,by positivity,?_⟩;intro q _ u k x t y z;let j:(x:Z)+2*π*t*I=(x:Z)+I*((2*π*t:C):Z):=by push_cast;ring
 rw[GF u y,qT,qe,j];let w:‖(2:Z)*π*I‖=2*π:=by simp[jH pi_pos]
 rw[w]
 let r:(|2*π*t|+2)^(-(3/2:C))<=XW t:=by
  dsimp[XW];apply es (by positivity)
  ·rw[ho,ho,jH pi_pos]
   norm_num;nlinarith[j0 t,pi_gt_three]
  ·norm_num
 calc
  _<=(2*π)^n*(D*((q:C)+2)^(1/2:C)*(|2*π*t|+2)^(-(3/2:C))):=kw (v q u k x (2*π*t) y z) (by positivity)
  _<=(2*π)^n*(D*((q:C)+2)^(1/2:C)*XW t):=by gcongr
  _=_:=by ring
lemma JI{q:o}[hP q](u:l Z q) (w:(uM u)){z:C}(x:1<=z)(y:z<=2)(n:o):ds (ZM n (Xy u z)):=by
 obtain⟨D,j,v⟩:=JG n
 exact JD ((JH u x).continuous_iteratedDeriv n (by simp)) (v q u w z · x y)
lemma GI(n:o):∃D:C,0<D/\∀(q:o) [hP q] (w:l Z q),(uM w)->∀ z x:C,1<=z->z<=2->1<x->‖ZX z (ZS (Zx w)) (1/x)‖<=D*((q:C)+2)^(1/2:C)*x^z/(W x)^n:=by
 obtain⟨D,p,f⟩:=JG n;let y:C:=∫t,XW t;refine⟨D*(|y|+1),by dsimp[y];positivity,?_⟩;intro q _ w c z x j v s;let k:0<x:=by linarith
 let e:0<W x:=ek s
 let b:=JI w c j v;let r:=JH w j;let d:(∫t,‖ZM n (Xy w z) t‖)<=D*((q:C)+2)^(1/2:C)*y:=GC (r.continuous_iteratedDeriv n (by simp)) (f q w c z · j v)
 let h:=WW r b n d (u:=W x) (by rwa [jH e]);rw[mellinInv_eq_fourierInv z _ (ql.mpr k),norm_smul,AF (ql.mpr k)]
 let g:-(W (1/x))=W x:=by simp
 rw[g];change(1/x)^(-z)*‖𝓕⁻ (Xy w z) (W x)‖<=_;rw[one_div,œ k.le,<-eu k.le,neg_neg];let m:y<=|y|+1:=by linarith[kg y]
 let a:0<=D*((q:C)+2)^(1/2:C):=by positivity
 calc
  _<=x^z*(D*((q:C)+2)^(1/2:C)*y/|W x|^n):=kw h (by positivity)
  _<=x^z*(D*((q:C)+2)^(1/2:C)*(|y|+1)/(W x)^n):=by rw[jH e];gcongr
  _=_:=by ring
def Qz{q:o}(x:l Z q)(n:o):Z:=x (n:Y q)*(b6 n:Z)
def Q9{q:o}(x:l Z q):Z:=by
 exact if x=1 then 1 else 0
lemma FV{q:o}(x:l Z q):‖Q9 x‖<=1:=by
 unfold Q9
 split_ifs <;> norm_num
lemma Hk{q:o}(x:l Z q){s:Z}(y:1<s.re):Yg (Qz x) s:=l.LSeriesSummable_twist_vonMangoldt x y
lemma Hj{q:o}[hP q](x:l Z q)(n:o):‖Qz x n‖<=W n:=by
 rw[Qz,qT,bM,en,j1 YB]
 exact(JQ YB (x.norm_le_one _)).trans
  b7
lemma Ho{q:o}[hP q](x:l Z q){s:Z}(y:1<s.re):Zk (Qz x) s/(s*(s+1))=ZS (Zx x) s+Q9 x*(1/((s-1)*s*(s+1))):=by
 let z:=Hm x y;change Az x s=Zk (Qz x) s-_ at z;let u:ZS (Zx x) s=Az x s/(s*(s+1)):=rfl;let w:s≠0:=by intro h;simp[h] at y;norm_num at y
 let j:s-1≠0:=by intro h;have:=jk bc h;simp at this;linarith
 let v:s+1≠0:=by intro h;have:=jk bc h;simp at this;linarith
 rw[u,z,Q9]
 split_ifs <;> field_simp <;> ring
lemma GJ{q:o}[hP q](z:l Z q) (k:(uM z)){y:C}(v:1<=y)(x:y<=2):VerticalIntegrable (ZS (Zx z)) y:=by
 have u:(2*π:C)≠0:=by positivity
 have w:=(JI z k v x 0).comp_mul_left' (inv_ne_zero u);simp only[iteratedDeriv_zero] at w
 have j:(λt:C=>Xy z y ((2*π)⁻¹*t))=(λt:C=>ZS (Zx z) (y+t*I)):=by
  ext t;dsimp[Xy];congr 1;push_cast;field_simp
 rwa [j] at w
lemma Hp{q:o}[hP q](y:l Z q) (k:(uM y)){u x:C}(z:1<u)(v:u<=2)(w:0<x):ZX u (ZS (Zx y)) (1/x)=Y8 (Qz y) x-Q9 y*XN (1/x):=by
 let j:Y8 (Qz y) x=ZX u (ZS (Zx y)) (1/x)+Q9 y*XN (1/x):=by
  rw[<-Td z.le w _ (Hk y (by simpa using z))]
  calc
   _=ZX u (λs=>ZS (Zx y) s+Q9 y*(1/((s-1)*s*(s+1)))) (1/x):=by
    unfold ZX;congr 1;apply du
    filter_upwards[] with t
    rw[Ho y (by simpa using z)]
   _=ZX u (ZS (Zx y)) (1/x)+ZX u (λs=>Q9 y*(1/((s-1)*s*(s+1)))) (1/x):=GM (ql.mpr w) (GJ y k z.le v) ((JY z).const_mul _)
   _=_:=by rw[GN,Ha z (ql.mpr w)]
 linear_combination -j
lemma Hn(n:o):∃D:C,0<D/\∀(q:o) [hP q] (y:l Z q),(uM y)->∀ u x:C,1<u->u<=2->1<x->‖Y8 (Qz y) x-Q9 y*(x:Z)/2‖<=D*((q:C)+2)^(1/2:C)*x^u/(W x)^n+1:=by
 obtain⟨D,e,r⟩:=GI n;refine⟨D,e,?_⟩;intro q _ y j u x v z k;let w:=Hp y j v z (by linarith:0<x);rw[H9 k.le] at w
 let t:Y8 (Qz y) x-Q9 y*(x:Z)/2=ZX u (ZS (Zx y)) (1/x)+Q9 y*((-1+1/(2*x):C):Z):=by
  push_cast at w ⊢
  linear_combination -w
 rw[t];apply(qR _ _).trans;apply jJ (r q y j u x v.le z k);rw[qT,bM,en]
 let c:|-1+1/(2*x)|<=1:=by
  rw[hm];let g:0<x:=by linarith
  let f:0<=1/(2*x):=by positivity
  let d:1/(2*x)<=1:=(jy (by positivity)).mpr (by linarith);constructor <;> linarith
 exact(kv (FV y) c (j0 _) (by norm_num)).trans_eq (qn _)
def Xe(a:o->Z)(x:C):Z:=∑n∈bk 0 ⌊x⌋₊,((x-(n:C):C):Z)*a n
lemma Mc{x h:C}(k:0<=h)(a:o->Z):Xe a (x+h)-Xe a x=(h:Z)*(∑n∈bk 0 ⌊x⌋₊,a n)+ ∑n∈bk ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:C):C):Z)*a n:=by
 let j:⌊x⌋₊<=⌊x+h⌋₊:=Fl (by linarith);let v:bk 0 ⌊x+h⌋₊=bk 0 ⌊x⌋₊ ∪ bk ⌊x⌋₊ ⌊x+h⌋₊:=by ext n;simp[bx,U8];omega
 let u:Disjoint (bk 0 ⌊x⌋₊) (bk ⌊x⌋₊ ⌊x+h⌋₊):=by rw[bp];intro n z y;simp[bx] at z y;omega
 unfold Xe;rw[v,U7 u]
 let w:(∑n∈bk 0 ⌊x⌋₊,((x+h-(n:C):C):Z)*a n)=(h:Z)*(∑n∈bk 0 ⌊x⌋₊,a n)+ ∑n∈bk 0 ⌊x⌋₊,((x-(n:C):C):Z)*a n:=by
  rw[dE,<-dP];apply dU rfl;intro n _;push_cast;ring
 rw[w];ring
lemma Me{x h L:C}(d:0<=x)(u:0<=h)(e:0<=L) (a:o->Z)(r:∀n∈bk ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖<=L):‖∑n∈bk ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:C):C):Z)*a n‖<=(h+1)*(h*L):=by
 let k:⌊x⌋₊<=⌊x+h⌋₊:=Fl (by linarith)
 have z (n:o) (z:n∈bk ⌊x⌋₊ ⌊x+h⌋₊):0<=x+h-(n:C)/\x+h-(n:C)<=h:=by
  obtain⟨j,w⟩:=bx.mp z
  let t:x<(n:C):=by
   let y:(⌊x⌋₊:C)+1<=n:=mod_cast j
   linarith[eQ x]
  let v:(n:C)<=x+h:=(eN (by linarith)).mp w;constructor <;> linarith
 let c:((bk ⌊x⌋₊ ⌊x+h⌋₊).card:C)<=h+1:=by rw[Nat.card_Ioc,pX k];let t:=eQ x;let v:=eL (by linarith:0<=x+h);linarith
 calc
  _<=∑n∈bk ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:C):C):Z)*a n‖:=qi _ _
  _<=∑_n∈bk ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by apply df;intro n y;rw[qT,bM,en,j1 (z n y).1];exact kv (z n y).2 (r n y) (qa _) u
  _=((bk ⌊x⌋₊ ⌊x+h⌋₊).card:C)*(h*L):=by simp
  _<=_:=kx c (kz u e)
lemma Hd{x h L:C}(c:0<=x)(v:0<h)(k:0<=L) (a:o->Z)(z:Z)(e:∀n∈bk ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖<=L):‖(∑n∈bk 0 ⌊x⌋₊,a n)-z*(x:Z)‖<=(‖Xe a (x+h)-z*((x+h:C):Z)^2/2‖+ ‖Xe a x-z*(x:Z)^2/2‖)/h+(h+1)*L+‖z‖*h/2:=by
 let T:=∑n∈bk ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:C):C):Z)*a n;let E (y:C):=Xe a y-z*(y:Z)^2/2
 let r:(h:Z)*((∑n∈bk 0 ⌊x⌋₊,a n)-z*(x:Z))=(E (x+h)-E x)-T+z*(h:Z)^2/2:=by
  let u:=Mc (x:=x) v.le a;change Xe a (x+h)-Xe a x=_+T at u;dsimp[E];push_cast
  linear_combination -u
 let j:h*‖(∑n∈bk 0 ⌊x⌋₊,a n)-z*(x:Z)‖<=(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖z‖*h^2/2:=by
  calc
   _=‖(h:Z)*((∑n∈bk 0 ⌊x⌋₊,a n)-z*(x:Z))‖:=by rw[qT,bM,en,jH v]
   _=‖(E (x+h)-E x)-T+z*(h:Z)^2/2‖:=jk norm r
   _<=‖E (x+h)-E x‖+‖T‖+‖z*(h:Z)^2/2‖:=(qR _ _).trans (jJ (qf _ _) kk)
   _<=(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖z‖*h^2/2:=by
    let t:‖T‖<=(h+1)*(h*L):=Me c v.le k a e;let w:‖z*(h:Z)^2/2‖=‖z‖*h^2/2:=by simp[qe,bM,en,jH v]
    rw[w];exact jJ (jJ (qf _ _) t) kk
 let u:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖z‖*h/2)=(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖z‖*h^2/2:=by field_simp
 dsimp[E] at j u;apply(GU v).mp;rw[kt _ h,kt _ h,u];exact j
lemma Md(a:o->Z){x:C}(y:0<x):Xe a x=(x:Z)*Y8 a x:=by
 unfold Xe Y8;rw[dE];apply dU rfl;intro n u;let z:(x:Z)≠0:=mod_cast y.ne'
 push_cast;field_simp
lemma Tg{x:C}(u:1<x):x^(1+1/W x)=eY 1*x:=by
 let y:0<x:=by linarith
 let z:W x≠0:=(ek u).ne';rw[ep y,ew,er y];rw[mul_one_div_cancel z];ring
lemma Hq(a:C):∃D:C,0<D/\∀(q:o) [hP q] (y:l Z q),(uM y)->∀x:C,1<x->1<=W x->‖Xe (Qz y) x-Q9 y*(x:Z)^2/2‖<=D*((q:C)+2)^(1/2:C)*x^2*(W x)^(-a)+x:=by
 obtain⟨D,c,t⟩:=Hn ⌈a⌉₊;refine⟨D*eY 1,by positivity,?_⟩;intro q _ y r x w k;let v:0<x:=by linarith
 let u:0<W x:=ek w;let j:1<1+1/W x:=by linarith[ql.mpr u]
 let z:1+1/W x<=2:=by have:1/W x<=1:=(jy u).mpr k;linarith
 let e:Xe (Qz y) x-Q9 y*(x:Z)^2/2=(x:Z)*(Y8 (Qz y) x-Q9 y*(x:Z)/2):=by
  rw[Md _ v];ring
 rw[e,qT,bM,en,jH v]
 calc
  _<=x*(D*((q:C)+2)^(1/2:C)*x^(1+1/W x)/(W x)^⌈a⌉₊+1):=kw (t q y r _ x j z w) v.le
  _=D*eY 1*((q:C)+2)^(1/2:C)*x^2*(W x)^(-(⌈a⌉₊:C))+x:=by rw[Tg w,eu u.le,et];ring
  _<=_:=by let d:a<=(⌈a⌉₊:C):=DF a;gcongr
end
-- Main
section
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma Hf(A B:C)(hA:0<A)(hB:0<B):∃M:C,0<M/\∀(q:o) [hP q] (z:l Z q),(uM z)->∀x:C,2<=x->1<=W x->(W x)^(2*A+2)<=x->(q:C)<=(W x)^B->‖ZG x z‖<=M*x*(W x)^(-A):=by
 obtain⟨D,hD,c⟩:=Hq (B+2*A+2);refine⟨15*D+8,by positivity,?_⟩
 intro q _ z f x hx u r hq;let L:=W x;let K:=A+2;let a:=B+2*A+2;let Q:=((q:C)+2)^(1/2:C);let h:=x/L^K;have w:0<x:=by linarith
 have R:1<x:=by linarith
 have v:0<L:=km uK u;have hK:0<K:=by dsimp[K];linarith
 have ha:0<a:=by dsimp[a];linarith
 have e:0<L^K:=ez v _;have j:0<h:=Af w e
 have X:1<=L^K:=Xn u hK.le;have I4:h<=x:=(jz w.le X);have H:L^K<=x:=by apply(Q4 u (show K<=2*A+2 by dsimp[K];linarith)).trans;exact r
 have I2:1<=h:=(kh e).mpr (by simpa using H);have i:x<=x+h:=by linarith
 have hy:1<x+h:=by linarith
 have m:x+h<=2*x:=by linarith
 have t:L<=W (x+h):=eh w i;have F:1<=W (x+h):=u.trans t
 have V:W (x+h)<=2*L:=by
  calc
   _<=W (x^2):=eh (by linarith) (by nlinarith)
   _=_:=by rw[bQe];rfl
 have Xs:0<=Q:=by dsimp[Q];positivity
 have hQ:Q<=3*L^B:=by
  have S:1<=(q:C)+2:=by have:=eC (α:=C) q;linarith
  have In:Q<=(q:C)+2:=by
   simpa only[ew] using
    Q4 S (show(1/2:C)<=1 by norm_num)
  have E2:1<=L^B:=Xn u hB.le;linarith
 let E (y:C):=‖Xe (Qz z) y-Q9 z*(y:Z)^2/2‖;have ML:E x<=D*Q*x^2*L^(-a)+x:=c q z f x R u
 have MM:E (x+h)<=4*D*Q*x^2*L^(-a)+2*x:=by
  calc
   _<=D*Q*(x+h)^2*(W (x+h))^(-a)+(x+h):=c q z f (x+h) hy F
   _<=D*Q*(2*x)^2*L^(-a)+2*x:=by apply jJ _ m;apply kv _ (es v t (neg_nonpos.mpr ha.le)) (by positivity) (by positivity);gcongr
   _=_:=by ring
 have s (n:o) (d:n∈bk ⌊x⌋₊ ⌊x+h⌋₊):‖Qz z n‖<=2*L:=by
  have ZI:0<(n:C):=by exact_mod_cast(show 0<n by have:=(bx.mp d).1;omega)
  have b:(n:C)<=x+h:=(eN (by linarith:0<=x+h)).mp (bx.mp d).2;exact(Hj z n).trans ((eh ZI b).trans V)
 have P:ZG x z=(∑n∈bk 0 ⌊x⌋₊,Qz z n)-Q9 z*(x:Z):=by
  simp only[ZG,XB,Qz,Q9]
  split_ifs <;> simp
 rw[P]
 have g:=Hd w.le j (show 0<=2*L by positivity) (Qz z) (Q9 z) s
 change _<=(E (x+h)+E x)/h+(h+1)*(2*L)+‖Q9 z‖*h/2 at g;have k:‖Q9 z‖*h/2<=h:=by have:=kx (FV z) j.le;linarith
 have U:(h+1)*(2*L)<=4*h*L:=by nlinarith
 have T:(E (x+h)+E x)/h<=15*D*x*L^(-A)+3*x*L^(-A):=by
  calc
   _<=(5*D*Q*x^2*L^(-a)+3*x)/h:=by apply js _ j.le;linarith
   _<=(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:=by gcongr
   _=(15*D*L^B*x^2*L^(-a)+3*x)/h:=by ring
   _=15*D*x*L^(-A)+3*L^K:=by
    dsimp[h];rw[jq,inv_div];have hr:L^B*L^(-a)*L^K=L^(-A):=by rw[<-ep v,<-ep v];congr 1;dsimp[a,K];ring
    field_simp
    linear_combination 15*D*x*hr
   _<=_:=by
    have ht:L^K<=x*L^(-A):=by
     calc
      _=L^(2*A+2)*L^(-A):=by rw[<-ep v];congr 1;dsimp[K];ring
      _<=_:=kx r (by positivity)
    nlinarith[ht]
 have N:h<=x*L^(-A):=by
  dsimp[h];rw[jq,<-eu v.le]
  exact kw (Q4 u (show -K<=-A by dsimp[K];linarith)) w.le
 have p:4*h*L<=4*x*L^(-A):=by
  calc
   _=4*x*L^(1-K):=by dsimp[h];rw[jq,h0 v,ew];ring
   _<=_:=kw (Q4 u (show 1-K<=-A by dsimp[K];linarith)) (by positivity)
 calc
  _<=(E (x+h)+E x)/h+(h+1)*(2*L)+‖Q9 z‖*h/2:=g
  _<=(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A):=jJ (jJ T (U.trans p)) (k.trans N)
  _=_:=by ring
lemma Ti:FF:=by
 intro A B r c;obtain⟨M,f,g⟩:=Hf A B r c
 let e:∀ᶠ x:C in bg,2<=x/\1<=W x/\(W x)^(2*A+2)<=x:=by
  filter_upwards[bh (2:C),bh (eY 1),J9 (2*A+2) (by norm_num:(0:C)<1)] with x y u b
  refine⟨y,?_,by simpa[ew] using b⟩;rw[<-eg (1:C)];exact eh (ef _) u
 obtain⟨x₀,w⟩:=zc.mp e;refine⟨M,f,kp x₀ 2,by have:=kj x₀ (2:C);linarith,?_⟩
 intro x y d h t q z;let:hP d:=⟨ne_of_gt h⟩;obtain⟨v,k,j⟩:=w x ((ki _ _).trans y);exact g d q z x v k j t
lemma FR:Fv:=W6 Ti
end
end
end Distribution
namespace Weights
-- Credit: @ddanila
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00d8df809767a9a347deeeb4b90f00b479a04221/proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard.R3.H2.lean
-- Adapted from the nine-block proof by kent234535 (https://lefttosolve.com/r/156199).
-- Banks, Freiberg and Maynard, Theorem 1.1, https://arxiv.org/abs/1404.5094
/-! Step H2 of reduction Erdos5.erdos_5.variants.hildebrand_maier.R2: an admissible family with small marked ratio.
The development below is from the Lean formalization OAI.NumberTheory.PrimeGaps by OpenAI
(github.com/openai/math, Apache License 2.0), ported to this Mathlib with small edits (lemma renames),
restricted to the declarations this step needs, with identifiers shortened and whitespace compressed
to fit the size cap. No statement was changed. -/
noncomputable section
open MeasureTheory renaming integral_mono->zd,integral_finsetSum->zg,integral_fintype_prod_volume_eq_prod->zh
open _root_ renaming Real->C,Nat->N,Fin->I,Finset->q,Continuous->F,HasCompactSupport->D,ContDiff->J,sq_pos_of_pos->Q1,sub_pos->Q2,subset_closure->Qk,continuous_id->Qn,div_mul_cancel₀->Qp,tendsto_order->Qy,contDiff_id->QD,div_le_div_iff_of_pos_right->QE,integral_inv_of_pos->Xb,one_div_mul_cancel->Xg
open Filter MeasureTheory
open scoped Topology ContDiff
section
open Set
def c9(R:C)(x:2<=R):ContDiffBump ((R+1)/2) where
 rIn:=(R-1)/2
 rOut:=R/2
 rIn_pos:=by linarith
 rIn_lt_rOut:=by linarith
def aF(R:C)(x:2<=R)(u:C):C:=c9 R x u/u
lemma jB{R:C}(x:2<=R){u:C}(y:u<=1/2):c9 R x u=0:=by
 apply n3;change R/2<=dist u ((R+1)/2);rw[nm,abs_of_nonpos (by linarith:u-(R+1)/2<=0)];linarith
lemma jg{R:C}(x:2<=R){u:C}(y:2*R<=u):c9 R x u=0:=by
 apply n3;change R/2<=dist u ((R+1)/2);rw[nm,abs_of_nonneg (by linarith:0<=u-(R+1)/2)];linarith
lemma cW{R:C}(x:2<=R){u:C}(y:u<=1/2):aF R x u=0:=by
 simp[aF,jB x y]
lemma jh{R:C}(x:2<=R){u:C}(y:2*R<=u):aF R x u=0:=by
 simp[aF,jg x y]
lemma f9{R:C}(x:2<=R){u:C}(y:u∈Icc 1 R):aF R x u=u⁻¹:=by
 let z:c9 R x u=1:=by apply nA;change dist u ((R+1)/2)<=(R-1)/2;rw[nm,abs_le];constructor <;> linarith[y.1,y.2]
 simp[aF,z]
lemma gd{R:C}(x:2<=R)(u:C):0<=aF R x u:=by
 by_cases y:u<=1/2
 ·rw[cW x y]
 ·exact k2 (n4 _) (by linarith)
lemma cQ{R:C}(y:2<=R):J C ∞ (aF R y):=by
 rw[contDiff_iff_contDiffAt];intro u;by_cases z:u=0
 ·subst u
  apply contDiffAt_const.congr_of_eventuallyEq
  filter_upwards[eventually_lt_nhds (show(0:C)<1/2 by norm_num)] with x v
  exact cW y v.le
 ·exact(nB _).div contDiffAt_id z
lemma dD{R:C}(x:2<=R):D (aF R x):=by
 unfold aF;simp[jq];exact((c9 R x).hasCompactSupport.mul_right (f':=λu:C=>u⁻¹))
lemma jo{R:C}(x:2<=R):ds (aF R x):=(cQ x).continuous.integrable_of_hasCompactSupport (dD x)
lemma g7{R:C}(x:2<=R):ds (λu=>aF R x u^2):=by
 apply((cQ x).continuous.pow 2).integrable_of_hasCompactSupport;simpa[u0] using(dD x).mul_right
lemma gJ{R:C}(x:2<=R):ds (λu=>u*aF R x u^2):=by
 apply(Qn.mul ((cQ x).continuous.pow 2)).integrable_of_hasCompactSupport;apply D.mul_left;simpa[u0] using(dD x).mul_right
lemma d9{R:C}(x:2<=R):nn R<=∫u,aF R x u:=by
 let y:(1:C)<=R:=by linarith
 let v:(∫u in (1:C)..R,aF R x u)=nn R:=by
  rw[kb.integral_congr (g:=λu:C=>u⁻¹) (by intro u z;rw[uIcc_of_le y] at z;exact f9 x z)]
  simpa using Xb (by norm_num:(0:C)<1) (by linarith:0< R)
 rw[<-v,kb.integral_of_le y]
 exact setIntegral_le_integral (jo x) (Filter.Eventually.of_forall (gd x))
lemma i6{R:C}(y:2<=R):0<∫u,aF R y u^2:=by
 apply integral_pos_of_integrable_nonneg_nonzero ((cQ y).continuous.pow 2) (g7 y) (λu=>u3 _) (x:=1)
 let h:=f9 y (show(1:C)∈Icc 1 R by constructor <;> linarith);simp[h]
lemma iw{R:C}(x:2<=R):(∫u,u*aF R x u^2)<=nn (4*R):=by
 let j:(∫u in (1/2:C)..(2*R),u*aF R x u^2)=∫u,u*aF R x u^2:=by
  apply kb.integral_eq_integral_of_support_subset;intro u y;constructor
  ·by_contra z
   let v:=cW x (le_of_not_gt z);exact y (by simp[v])
  ·by_contra z
   let v:=jh x (le_of_not_ge z);exact y (by simp[v])
 rw[<-j]
 calc
  _<=∫u in (1/2:C)..(2*R),u⁻¹:=by
   apply kb.integral_mono_on (by linarith) (gJ x).intervalIntegrable
   ·apply kb.intervalIntegrable_inv (f:=λu:C=>u)
    ·intro u y
     rw[uIcc_of_le (by linarith:(1/2:C)<=2*R)] at y;linarith[y.1]
    ·exact Qn.continuousOn
   ·intro u y
    let w:0<u:=by linarith[y.1]
    let t:0<=c9 R x u:=n4 _;let k:c9 R x u<=1:=nE _
    calc
     u*aF R x u^2=c9 R x u^2/u:=by dsimp[aF];field_simp
     _<=1/u:=js (by nlinarith) w.le
     _=_:=one_div u
  _=_:=by rw[Xb (by norm_num:(0:C)<1/2) (by linarith:0<2*R)];congr 1;ring
lemma gC{L R:C} (aR:0<L)(y:2<=R):∃g:C->C,J C ∞ g/\D g/\uI g⊆Ioi 0/\(∀u,0<=g u)/\(∫u,g u^2)=1/\(∫u,g u)=h3 L/\(∫u,u*g u^2)=L*(∫u,u*aF R y u^2) /(∫u,aF R y u)^2:=by
 let A:C:=∫u,aF R y u;let Q:C:=∫u,aF R y u^2;let B:C:=∫u,u*aF R y u^2
 let f:0<A:=km (ek (by linarith:1< R)) (d9 y)
 let h:0<Q:=i6 y;let d:0< h3 L:=C.sqrt_pos.2 aR
 let nS:=h1 aR.le;let a:C:=A/(h3 L*Q);let b:C:=A^2/(L*Q);let e:0<a:=by dsimp[a];positivity
 let z:0<b:=by dsimp[b];positivity
 let g:C->C:=λu=>a*aF R y (b*u);let k:J C ∞ g:=jm.mul ((cQ y).comp (jm.mul QD))
 let w:D g:=by exact((dD y).comp_smul z.ne').mul_left
 let t:uI g⊆Ioi 0:=by
  let c:uI g⊆Ici ((1/2)/b):=by
   apply jj _ isClosed_Ici;intro u v;by_contra r;let j:b*u<=1/2:=by have:=(lt_div_iff₀ z).mp (kn r);nlinarith
   exact v (by dsimp[g];rw[cW y j,qD])
  intro u v;exact km (by positivity:(0:C)<(1/2)/b) (c v)
 let pH:(∫u,g u)=a*b⁻¹*A:=by dsimp[g];rw[dv,Measure.integral_comp_mul_left];rw[jH (kc.mpr z)];simp[u2,A];ring
 let pI:(∫u,g u^2)=a^2*b⁻¹*Q:=by
  simp[g,q3]
  rw[dv];change a^2*(∫u,(λx=>aF R y x^2) (b*u))=_;rw[Measure.integral_comp_mul_left (λx=>aF R y x^2) b,jH (kc.mpr z)]
  simp[u2,Q];ring
 let qo:(∫u,u*g u^2)=(a^2/b)*b⁻¹*B:=by
  calc
   _=∫u,(a^2/b)*((b*u)*aF R y (b*u)^2):=by
    apply du
    filter_upwards[] with u
    dsimp[g];field_simp
   _=_:=by
    rw[dv];change(a^2/b)*(∫u,(λx=>x*aF R y x^2) (b*u))=_;rw[Measure.integral_comp_mul_left (λx=>x*aF R y x^2) b,jH (kc.mpr z)]
    simp[u2,B];ring
 refine⟨g,k,w,t,(λu=>kz e.le (gd y _)),?_,?_,?_⟩
 ·rw[pI]
  dsimp[a,b];field_simp;nlinarith[nS]
 ·rw[pH]
  dsimp[a,b];field_simp;nlinarith[nS]
 ·rw[qo]
  change(a^2/b)*b⁻¹*B=L*B/A^2;dsimp[a,b];field_simp;rw[nS]
lemma gQ{L w:C} (aR:0<L)(pQ:0<w):∃g:C->C,J C ∞ g/\D g/\uI g⊆Ioi 0/\(∀u,0<=g u)/\(∫u,g u^2)=1/\(∫u,g u)=h3 L/\(∫u,u*g u^2)<w:=by
 let t:C:=max (nn 4) (2*L/w)+1;let oW:nn 4<t:=by dsimp[t];linarith[ki (nn 4) (2*L/w)]
 let o8:2*L/w<t:=by dsimp[t];linarith[kj (nn 4) (2*L/w)]
 let v:0<t:=lt_trans (ek (by norm_num:(1:C)<4)) oW;let R:C:=eY t
 let x:2<=R:=by
  have:4< R:=by dsimp[R];rw[<-ee (by norm_num:(0:C)<4)];exact C.exp_lt_exp.mpr oW
  linarith
 obtain⟨g,k,j,z,r,e,c,y⟩:=gC aR x
 refine⟨g,k,j,z,r,e,c,?_⟩;rw[y];let d:t<=∫u,aF R x u:=by simpa[R,eg] using d9 x
 let s:(∫u,u*aF R x u^2)<=nn 4+t:=by convert iw x using 1;rw[nr (by norm_num:(4:C)≠0) (by exact(ef t).ne':R≠0)];simp[R,eg]
 apply(k0 (Q1 (v.trans_le d))).mpr;let b:2*L<t*w:=(k0 pQ).mp o8;let h:t^2<=(∫u,aF R x u)^2:=by nlinarith
 let f:(∫u,u*aF R x u^2)<2*t:=by linarith
 nlinarith
def aO(g:C->C)(k:C)(u:C):C:=k*g (k*u)^2
def bC(g:C->C)(k:C)(j:N)(t:I j->C):C:=∏i,h3 k*g (k*t i)
def H(p:C->C)(j:N)(t:I j->C):C:=∏i,p (t i)
def G{j:N}(t:I j->C):C:=∑i,t i
lemma gO(g:C->C){k:C}(x:0<=k) (j:N)(t:I j->C):bC g k j t^2=H (aO g k) j t:=by
 simp[bC,H,<-q.prod_pow,q3,h1 x,aO]
lemma dK{g:C->C}{k:C}(y:0<k)(x:(∫u,g u^2)=1):(∫u,aO g k u)=1:=by
 unfold aO;rw[dv,Measure.integral_comp_mul_left (λu=>g u^2) k,jH (kc.mpr y),u2,x]
 field_simp
lemma eO(g:C->C){k:C}(x:0<k):(∫u,u*aO g k u)=(∫u,u*g u^2)/k:=by
 calc
  _=∫u,(k*u)*g (k*u)^2:=by
   apply du
   filter_upwards[] with u
   dsimp[aO];ring
  _=_:=by
   rw[Measure.integral_comp_mul_left (λu=>u*g u^2) k,jH (kc.mpr x),u2]
   ring
lemma dL{p:C->C}(x:(∫u,p u)=1)(j:N):(∫t:I j->C,H p j t)=1:=by
 simp[H,integral_fintype_prod_volume_eq_pow,x,qp]
lemma dN{p:C->C}(x:∀u,0<=p u) (j:N)(t:I j->C):0<=H p j t:=dF λi _=>x (t i)
lemma dY{p:C->C}(x:D p)(j:N):D (H p j):=by
 apply D.of_support_subset_isCompact (isCompact_univ_pi λ_=>x);intro t y i _
 exact Qk (show t i∈um p from (q.prod_ne_zero_iff.mp y) i (dC i))
lemma f6{p:C->C}(x:F p)(j:N):F (H p j):=by
 unfold H;fun_prop
lemma dG{p:C->C}(y:F p) (x:D p)(j:N):ds (H p j):=(f6 y j).integrable_of_hasCompactSupport (dY x j)
lemma bF{p:C->C}{j:N}(z:F p) (x:D p){P:(I j->C)->C}(y:F P):ds (λt=>P t*H p j t):=(y.mul (f6 z j)).integrable_of_hasCompactSupport ((dY x j).mul_left)
lemma i7{p f:C->C}{j:N} (i:I j)(t:I j->C):f (t i)*H p j t=∏l,(if l=i then f (t l) else 1)*p (t l):=by
 rw[pp];simp[H]
lemma i9{p f:C->C}{j:N} (i l:I j)(x:i≠l)(t:I j->C):(f (t i)*f (t l))*H p j t=∏a,(if a=i then f (t a) else if a=l then f (t a) else 1)*p (t a):=by
 let z:(λa:I j=>if a=i then f (t a) else if a=l then f (t a) else 1) =λa=>(if a=i then f (t a) else 1)*(if a=l then f (t a) else 1):=by
  funext a;by_cases y:a=i
  ·subst a
   simp[x]
  ·simp[y]
 rw[pp,z,pp];simp[H]
lemma fO{p f:C->C}{j:N} (y:(∫u,p u)=1)(i:I j):(∫t:I j->C,f (t i)*H p j t)=∫u,f u*p u:=by
 simp only[i7]
 rw[zh (λl u=>(if l=i then f u else 1)*p u)]
 have x:(λl:I j=>∫u:C,(if l=i then f u else 1)*p u) =λl=>if l=i then ∫u,f u*p u else 1:=by
  funext l
  split_ifs with z
  ·rfl
  ·simpa only[qn] using y
 rw[x];simp
lemma f5{p f:C->C}{j:N} (w:(∫u,p u)=1)(i l:I j)(x:i≠l):(∫t:I j->C,(f (t i)*f (t l))*H p j t) =(∫u,f u*p u)^2:=by
 simp only[i9 i l x]
 rw[zh (λa u=>(if a=i then f u else if a=l then f u else 1)*p u)]
 have v:(λa:I j=>∫u:C,(if a=i then f u else if a=l then f u else 1)*p u) =λa=>(if a=i then ∫u,f u*p u else 1) *(if a=l then ∫u,f u*p u else 1):=by
  funext a;by_cases z:a=i
  ·subst a
   simp[x]
  ·by_cases y:a=l
   ·subst a
    simp[x.symm]
   ·simp[z,y,w]
 rw[v,pp];simp[u0]
lemma jL{p:C->C}(y:F p) (x:D p)(j:(∫u,p u)=1):(∫u,(u-∫v,v*p v)*p u)=0:=by
 simp[sub_mul]
 let z:ds p:=y.integrable_of_hasCompactSupport x;let w:ds (λu=>u*p u):=(Qn.mul y).integrable_of_hasCompactSupport x.mul_left
 rw[integral_sub w (z.const_mul _),dv,j];ring
lemma gR{p:C->C}(w:F p) (z:D p)(y:(∫u,p u)=1)(j:N):(∫t:I j->C,(G t-(j:C)*∫u,u*p u)^2 *H p j t)=(j:C)*∫u,(u-∫v,v*p v)^2*p u:=by
 let m:C:=∫u,u*p u
 have k (t:I j->C):(G t-(j:C)*m)^2*H p j t=∑i,∑l,((t i-m)*(t l-m))*H p j t:=by
  have c:G t-(j:C)*m=∑i:I j,(t i-m):=by simp[G,dk]
  rw[c,u0,dh];simp only[dE,dh]
 change(∫t:I j->C,(G t-(j:C)*m)^2 *H p j t)=(j:C)*∫u,(u-m)^2*p u
 simp only[k]
 have x (i l:I j):ds (λt:I j->C=>((t i-m)*(t l-m))*H p j t):=bF w z (by fun_prop)
 rw[zg _ (λi _=>integrable_finsetSum _ (λl _=>x i l))];simp only[zg _ (λl _=>x _ l)]
 have r (i l:I j):(∫t:I j->C,((t i-m)*(t l-m))*H p j t) =if l=i then ∫u,(u-m)^2*p u else 0:=by
  split_ifs with e
  ·subst l
   simpa only[<-u0] using (fO (f:=λu=>(u-m)^2) y i)
  ·rw[f5 (f:=λu=>u-m) y i l (Ne.symm e),jL w z y]
   norm_num
 simp only[r];simp[m]
lemma dH{g:C->C}(x:F g)(k:C):F (aO g k):=by
 unfold aO;fun_prop
lemma dM{g:C->C}(y:D g){k:C}(z:k≠0):D (aO g k):=by
 let x:D (λu=>g (k*u)^2):=by let x:=(y.comp_smul z).mul_right (f':=λu=>g (k*u));change D (λu=>g (k*u)*g (k*u)) at x;simpa[u0] using x
 exact x.mul_left
lemma jc(g:C->C){k:C}(x:0<k):(∫u,(u-(∫v,v*g v^2)/k)^2*aO g k u) =(∫u,(u-∫v,v*g v^2)^2*g u^2)/k^2:=by
 let m:C:=∫u,u*g u^2
 calc
  _=k⁻¹*∫u,(k*u-m)^2*g (k*u)^2:=by
   rw[<-dv];apply du
   filter_upwards[] with u
   dsimp[aO];change(u-m/k)^2*(k*g (k*u)^2)=_;field_simp
  _=_:=by
   rw[Measure.integral_comp_mul_left (λu=>(u-m)^2*g u^2) k,jH (kc.mpr x),u2]
   dsimp[m];ring
lemma jS{p z:C->C}(k:F p) (y:D p)(n:∀u,0<=p u)(r:(∫u,p u)=1) (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1){w d:C}(i:0<d)(a:∀s≤w,z s=1) (j:N)(pU:(j:C)*(∫u,u*p u)+d<=w):1-((j:C)*∫u,(u-∫v,v*p v)^2*p u)/d^2<=
  ∫t:I j->C,H p j t*z (G t)^2:=by
 let m:C:=(j:C)*(∫u,u*p u);let f:=dG k y j
 let c:ds (λt:I j->C=>H p j t*z (G t)^2):=by
  simpa[kt] using (bF k y (P:=λt:I j->C=>z (G t)^2) (by unfold G;fun_prop))
 let l:ds (λt:I j->C=>(G t-m)^2*H p j t):=bF k y (by unfold G;fun_prop)
 have h (t:I j->C):H p j t-H p j t*z (G t)^2<=((G t-m)^2*H p j t)/d^2:=by
  let m8:=dN n j t;let Q:=cV (G t);let S:=cO (G t);by_cases Y:G t<=w
  ·rw[a _ Y]
   simpa[qp,q0,sub_self] using (k2 (kz (u3 _) m8) (u3 d))
  ·let Z:d<=G t-m:=by dsimp[m];linarith
   let e:0<d^2:=Q1 i;apply(kh e).mpr;let g:0<=z (G t)^2:=u3 _;let b:d^2<=(G t-m)^2:=by nlinarith
   calc
    _<=H p j t*d^2:=kx (uA _ (kz m8 g)) e.le
    _<=_:=by nlinarith[kw b m8]
 let x:=zd (f.sub c) (l.div_const (d^2)) h
 dsimp[Pi.sub_apply] at x;rw[integral_sub f c,dL r,integral_div] at x;change 1-_<=(∫t:I j->C,(G t-(j:C)*(∫u,u*p u))^2*H p j t)/d^2 at x
 rw[gR k y r] at x;linarith
lemma lO{p z:C->C}(y:F p) (x:D p)(k:∀u,0<=p u)(w:(∫u,p u)=1) (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1)(j:N):(∫t:I j->C,H p j t*z (G t)^2)<=1:=by
 rw[<-dL w j];apply zd
 ·simpa[kt] using
   (bF y x (P:=λt:I j->C=>z (G t)^2) (by unfold G;fun_prop))
 ·exact dG y x j
 ·intro t
  let e:=cV (G t);let r:=cO (G t);let v:z (G t)^2<=1:=by nlinarith
  simpa[q0] using kw v (dN k j t)
def cZ(w U:C)(s:C):C:=1-C.smoothTransition ((s-w)/(U-w))
lemma k3(w U:C):J C ∞ (cZ w U):=by
 unfold cZ
 exact jm.sub (C.smoothTransition.contDiff.comp ((QD.sub jm).div_const _))
lemma k4(w U s:C):0<=cZ w U s:=sub_nonneg.mpr (C.smoothTransition.le_one _)
lemma k5(w U s:C):cZ w U s<=1:=uA _ (C.smoothTransition.nonneg _)
lemma k6{w U s:C}(x:w<U)(y:s<=w):cZ w U s=1:=by
 unfold cZ
 rw[C.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr y) (Q2.mpr x).le),sub_zero]
lemma kH{w U s:C}(x:w<U)(y:U<=s):cZ w U s=0:=by
 unfold cZ;rw[C.smoothTransition.one_of_one_le ((kh (Q2.mpr x)).mpr (by linarith))];ring
def bY(g z:C->C)(k s:C):C:=∫u,g u*z (s+u/k)
lemma f7{g z:C->C}(v:F g) (x:D g)(bU:F z)(k:C):F (bY g z k):=by
 rw[<-continuousOn_univ];apply continuousOn_integral_of_compact_support x
 ·exact(show F (ur λs u:C=>g u*z (s+u/k)) by
   unfold ur;fun_prop).continuousOn
 ·intro s u _ y
  rw[image_eq_zero_of_notMem_tsupport y,uL]
lemma jM{g z:C->C}(y:F g) (x:D g)(bU:F z)(k s:C):ds (λu=>g u*z (s+u/k)):=(y.mul (bU.comp (by fun_prop))).integrable_of_hasCompactSupport x.mul_right
lemma g5{g z:C->C}(x:∀u,0<=g u) (bU:∀s,0<=z s)(k s:C):0<=bY g z k s:=dw λu=>kz (x u) (bU _)
lemma gT{g z:C->C}(y:F g) (x:D g)(bU:F z) (v:∀u,0<=g u)(cO:∀s,z s<=1)(k s:C):bY g z k s<=∫u,g u:=by
 apply zd (jM y x bU k s) (y.integrable_of_hasCompactSupport x)
 intro u;simpa[q0] using kw (cO _) (v u)
lemma kC{g z:C->C}{k w B s:C}(e:0<k) (t:∀u∈um g,u<=B) (j:∀x≤w,z x=1)(c:s<=w-B/k):bY g z k s=∫u,g u:=by
 apply du
 filter_upwards[] with u
 by_cases y:g u=0
 ·simp[y,uL]
 ·rw[j (s+u/k) ?_,q0]
  let v:=t u y;let r:=(QE e).mpr v;linarith
def bR(g z:C->C)(L k:C)(j:N)(s:C):C:=z s-(h3 (((j:C)+1)/k)/h3 L)*bY g z k s
lemma iz{g z:C->C}(y:F g) (x:D g)(bU:F z)(L k:C)(j:N):F (bR g z L k j):=bU.sub ((f7 y x bU k).const_mul _)
lemma iE{g z:C->C}{L k:C} (aR:0<L)(h:0<k)(f:F g)(w:D g) (y:∀u,0<=g u)(e:(∫u,g u)=h3 L) (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1) (j:N)(c:(j:C)+1<=k)(s:C):
 |bR g z L k j s|<=1:=by
 let r:0< h3 L:=C.sqrt_pos.mpr aR
 let d:=g5 y cV k s;let v:=gT f w bU y cO k s;rw[e] at v;let x:0<=h3 (((j:C)+1)/k)/h3 L:=by positivity
 let t:h3 (((j:C)+1)/k)<=1:=by apply(nq).mpr;exact⟨by norm_num,by rw[qp];exact(jy h).mpr c⟩
 let b:(h3 (((j:C)+1)/k)/h3 L)*bY g z k s<=1:=calc
  _<=(h3 (((j:C)+1)/k)/h3 L)*h3 L:=kw v x
  _=h3 (((j:C)+1)/k):=Qp _ r.ne'
  _<=1:=t
 let qw:=kz x d;unfold bR;rw[abs_le];constructor <;> linarith[cV s,cO s]
lemma jT{g z:C->C}{L k w B s:C} (aR:0<L)(v:0<k) (t:(∫u,g u)=h3 L) (r:∀u∈um g,u<=B)(e:0<=B) (y:∀x≤w,z x=1)(c:s<=w-B/k)(j:N):bR g z L k j s=1-h3 (((j:C)+1)/k):=by
 unfold bR
 rw[kC v r y c,t,y s (by linarith[k2 e v.le]),Qp _ (C.sqrt_pos.mpr aR).ne']
lemma jU{p b:C->C}(z:F p) (y:D p)(l:∀u,0<=p u)(e:(∫u,p u)=1) (R:F b)(h:∀s,|b s|<=1){w d eta:C}(Y:0<d)(qu:0<=eta) (n:∀s≤w,b s^2<=eta)(j:N) (pU:(j:C)*(∫u,u*p u)+d<=w):(∫t:I j->C,H p j t*b (G t)^2)<=
  eta+((j:C)*∫u,(u-∫v,v*p v)^2*p u)/d^2:=by
 let m:C:=(j:C)*(∫u,u*p u);let r:=dG z y j
 let i:ds (λt:I j->C=>H p j t*b (G t)^2):=by
  simpa[kt] using (bF z y (P:=λt:I j->C=>b (G t)^2) (by unfold G;fun_prop))
 let c:ds (λt:I j->C=>(G t-m)^2*H p j t):=bF z y (by unfold G;fun_prop)
 have f (t:I j->C):H p j t*b (G t)^2<=eta*H p j t +((G t-m)^2*H p j t)/d^2:=by
  let m8:=dN l j t;let S:0<=((G t-m)^2*H p j t)/d^2:=by positivity
  by_cases Z:G t<=w
  ·let k:=n _ Z
   nlinarith[kw k m8]
  ·let Q:d<=G t-m:=by dsimp[m];linarith
   let a:0<d^2:=Q1 Y;let g:d^2<=(G t-m)^2:=by nlinarith
   let qC:H p j t<=((G t-m)^2*H p j t)/d^2:=by
    apply(kh a).mpr;nlinarith[kw g m8]
   let k:b (G t)^2<=1:=by have:=abs_le.mp (h (G t));nlinarith
   nlinarith[kw k m8,kz qu m8]
 let x:=zd i ((r.const_mul eta).add (c.div_const (d^2))) f
 dsimp[Pi.add_apply] at x;rw[integral_add (r.const_mul eta) (c.div_const (d^2)),dv,dL e,q0,integral_div] at x
 change _<=eta+(∫t:I j->C,(G t-(j:C)*(∫u,u*p u))^2*H p j t)/d^2 at x
 rwa [gR z y e] at x
lemma eW{g:C->C}(y:um g⊆Ioi 0):0<=∫u,u*g u^2:=by
 apply dw;intro u;by_cases x:g u=0
 ·simp[x,zero_pow (by decide:2≠0),qD,Pi.zero_apply,le_refl]
 ·exact kz (y x).le (u3 _)
lemma f8{g:C->C}{k:C}(x:0<k) (z:0<=∫u,u*g u^2)(j:N)(y:(j:C)<=k):(j:C)*(∫u,u*aO g k u)<=∫u,u*g u^2:=by
 rw[eO g x];have:(j:C)/k<=1:=(jy x).mpr y;let h:=kx this z;simpa[k1,ku,qn] using h
lemma e4{g:C->C}{k:C}(x:0<k) (j:N)(w:(j:C)<=k):(j:C)*(∫u,(u-∫v,v*aO g k v)^2 *aO g k u)<=(∫u,(u-∫v,v*g v^2)^2*g u^2)/k:=by
 rw[eO g x,jc g x];have z:0<=∫u,(u-∫v,v*g v^2)^2*g u^2:=dw λu=>kz (u3 _) (u3 _)
 have y:(j:C)/k^2<=1/k:=by apply(div_le_div_iff₀ (Q1 x) x).mpr;nlinarith
 have h:=kx y z;simpa only[k1,ku,qn] using h
lemma dS{g z:C->C}{k w:C} (x:0<k)(Y:F g)(b:D g) (n:um g⊆Ioi 0)(m:(∫u,g u^2)=1) (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1) (p:∀s≤w,z s=1)(r:(∫u,u*g u^2)<w) (j:N)(f:(j:C)<=k):
 let d:=w-∫u,u*g u^2;let v:=∫u,(u-∫v,v*g v^2)^2*g u^2
 1-v/(k*d^2)<=(∫t:I j->C,H (aO g k) j t*z (G t)^2)/\(∫t:I j->C,H (aO g k) j t*z (G t)^2)<=1:=by
 dsimp only;let h:=dH Y k;let y:=dM b x.ne';let c:∀u,0<=aO g k u:=λu=>kz x.le (u3 _);let e:=dK x m;constructor
 ·let Q:=jS h y c e bU cV cO
   (Q2.mpr r) p j (by have:=f8 x (eW n) j f;linarith)
  let Z:=e4 (g:=g) x j f;let a:0<(w-∫u,u*g u^2)^2:=Q1 (Q2.mpr r);let i:=js Z a.le
  let l:(∫u,(u-∫v,v*g v^2)^2*g u^2)/k/(w-∫u,u*g u^2)^2 =(∫u,(u-∫v,v*g v^2)^2*g u^2)/(k*(w-∫u,u*g u^2)^2):=by rw[div_div]
  rw[l] at i;linarith
 ·exact lO h y c e bU cV cO j
lemma kJ{k r:C}(x:0<k)(z:0<=r) (j:N)(mO:(j:C)+1<=k)(nT:k-r<=(j:C)+1):(1-h3 (((j:C)+1)/k))^2<=(r/k)^2:=by
 let u:0<=((j:C)+1)/k:=by positivity
 let y:((j:C)+1)/k<=1:=(jy x).mpr mO;let d:h3 (((j:C)+1)/k)^2=((j:C)+1)/k:=h1 u;let v:=C.sqrt_nonneg (((j:C)+1)/k)
 let w:h3 (((j:C)+1)/k)<=1:=(nq).mpr ⟨by norm_num,by simpa using y⟩;let t:((j:C)+1)/k<=h3 (((j:C)+1)/k):=by nlinarith
 let c:1-r/k<=((j:C)+1)/k:=by have:=(QE x).mpr nT;rw[sub_div,div_self x.ne'] at this;exact this
 let e:0<=r/k:=k2 z x.le;nlinarith
lemma gP{g z:C->C}{L k r w B:C}(aR:0<L)(x:0<k)(A:0<=r) (e:F g)(y:D g) (a:um g⊆Ioi 0)(n:∀u,0<=g u) (p:(∫u,g u^2)=1)(c:(∫u,g u)=h3 L) (Q:∀u∈um g,u<=B)(Z:0<=B)
 (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1)(b:∀s≤w,z s=1)(l:(∫u,u*g u^2)<w)(M:B/k<=(w-∫u,u*g u^2)/2)(j:N)(mO:(j:C)+1<=k)(nT:k-r<=(j:C)+1):
 let d:=w-∫u,u*g u^2;let v:=∫u,(u-∫v,v*g v^2)^2*g u^2
 (∫t:I j->C,H (aO g k) j t *bR g z L k j (G t)^2)<=(r/k)^2+4*v/(k*d^2):=by
 dsimp only;let d:C:=w-∫u,u*g u^2;let R:0<d:=Q2.mpr l;let X:=dH e k;let h:=dM y x.ne';let Y:∀u,0<=aO g k u:=λu=>kz x.le (u3 _);let m:=dK x p
 let S:=jU X h Y m (iz e y bU L k j) (iE aR x e y n c bU cV cO j mO) (w:=w-B/k) (d:=d/2) (div_pos R (by norm_num)) (u3 (r/k)) (λs E=>by
   rw[jT aR x c Q Z b E j];exact kJ x A j mO nT) j (by
   have:=f8 x (eW a) j (by linarith);dsimp[d];linarith)
 let T:=e4 (g:=g) x j (by linarith);let f:=js T (u3 (d/2));have i (v:C):v/k/(d/2)^2=4*v/(k*d^2):=by field_simp;norm_num
 rw[i] at f;exact S.trans (jJ (le_refl _) f)
def K(L:C)(j:N):C:=L^j/(fL j)
lemma e5{L:C}(aR:0<L)(j:N):0<K L j:=div_pos (pow_pos aR j) (mod_cast Nat.factorial_pos j)
lemma n8(L:C)(j:N):K L (j+1)=K L j*L/((j:C)+1):=by
 unfold K;rw[pow_succ,Nat.factorial_succ];push_cast;rw[k1,div_div,kt ((fL j):C)]
lemma kL{L k:C}(aR:0<L)(x:0<k)(j:N):h3 (K L j)*(h3 k/k) /h3 (K L (j+1))=h3 (((j:C)+1)/k)/h3 L:=by
 let y:=e5 aR j;let z:=e5 aR (j+1)
 let c:=C.sqrt_pos.mpr aR;let e:=C.sqrt_pos.mpr x;let t:=C.sqrt_pos.mpr y;let qE:=C.sqrt_pos.mpr z;let u:0<(j:C)+1:=by positivity
 let v:(h3 (((j:C)+1)/k))^2=((j:C)+1)/k:=h1 (k2 u.le x.le)
 let d:(h3 (K L j)*(h3 k/k) /h3 (K L (j+1)))^2 =(h3 (((j:C)+1)/k)/h3 L)^2:=by
  rw[kE,q3,kE,h1 y.le,h1 x.le,h1 z.le,kE,v,h1 aR.le,n8]
  field_simp[y.ne',x.ne',aR.ne',u.ne']
 let r:0<=h3 (K L j)*(h3 k/k) /h3 (K L (j+1)):=by positivity
 let w:0<=h3 (((j:C)+1)/k)/h3 L:=by positivity
 nlinarith
lemma lK(g:C->C)(k:C)(j:N)(t:I j->C)(u:C):bC g k (j+1) (w3 t u)=bC g k j t*h3 k*g (k*u):=by
 unfold bC;rw[wU];simp[wK,wR];ring
lemma lP(j:N)(t:I j->C)(u:C):G (w3 t u)=G t+u:=by
 unfold G;rw[we];simp[wK,wR]
def O(g z:C->C)(L k r:C) (j:N)(t:I j->C):C:=((-1:C)^j/(h3 r*h3 (K L j))) *bC g k j t*z (G t)
def aZ{j:N}(f:(I (j+1)->C)->C) (t:I j->C):C:=∫u:C,f (w3 t u)
lemma k7{g z:C->C}{L k r:C} (x:0<k)(j:N)(t:I j->C):aZ (O g z L k r (j+1)) t =((-1:C)^(j+1)/(h3 r*h3 (K L (j+1)))) *bC g k j t*(h3 k/k)*bY g z k (G t):=by
 unfold aZ O;simp[lK,lP]
 let A:=((-1:C)^(j+1)/(h3 r*h3 (K L (j+1)))) *bC g k j t*h3 k
 let y:(λu=>((-1:C)^(j+1)/(h3 r*h3 (K L (j+1)))) *(bC g k j t*h3 k*g (k*u))*z (G t+u)) =λu=>A*(g (k*u)*z (G t+(k*u)/k)):=by
  funext u;dsimp[A];rw[mul_div_cancel_left₀ _ x.ne'];ring
 rw[y,dv];rw[Measure.integral_comp_mul_left (λu=>g u*z (G t+u/k)) k,jH (kc.mpr x),u2]
 unfold bY;dsimp[A];ring
lemma d5(g z:C->C){L r:C} (aR:0<L)(x:0< r)(k:C)(j:N)(t:I j->C):h3 (K L j)*O g z L k r j t =((-1:C)^j/h3 r)*bC g k j t*z (G t):=by
 let u:h3 (K L j)≠0:=(C.sqrt_pos.mpr (e5 aR j)).ne';let y:h3 r≠0:=(C.sqrt_pos.mpr x).ne';unfold O;field_simp
lemma e6(g z:C->C){L k r:C} (aR:0<L)(x:0<k)(y:0< r)(j:N)(t:I j->C):h3 (K L j) *(O g z L k r j t +aZ (O g z L k r (j+1)) t) =((-1:C)^j/h3 r)*bC g k j t *bR g z L k j (G t):=by
 rw[mul_add,d5 g z aR y,k7 x];let w:h3 r≠0:=(C.sqrt_pos.mpr y).ne';let v:h3 (K L (j+1))≠0:=(C.sqrt_pos.mpr (e5 aR (j+1))).ne'
 let u:=kL aR x j;unfold bR;rw[<-u,pow_succ];field_simp;ring
lemma kD(j:N):((-1:C)^j)^2=1:=by rw[<-pow_mul,pV,pow_mul];simp
lemma l9(g z:C->C){L r k:C} (aR:0<L)(y:0< r)(u:0<=k)(j:N)(t:I j->C):K L j*O g z L k r j t^2 =(1/r)*(H (aO g k) j t*z (G t)^2):=by
 let h:=jk (λx:C=>x^2) (d5 g z aR y k j t);simp[q3,kE,h1 (e5 aR j).le,h1 y.le,gO g u,kD] at h
 simpa[ks] using h
lemma kM(g z:C->C){L r k:C} (aR:0<L)(u:0< r)(y:0<k)(j:N)(t:I j->C):K L j*(O g z L k r j t +aZ (O g z L k r (j+1)) t)^2 =(1/r)*(H (aO g k) j t *bR g z L k j (G t)^2):=by
 let h:=jk (λx:C=>x^2) (e6 g z aR y u j t);simp[q3,kE,h1 (e5 aR j).le,h1 u.le,gO g y.le,kD] at h
 simpa[ks] using h
def cw{j:N}(f:(I j->C)->C):C:=∫t,f t^2
lemma nC{j:N}(f:(I j->C)->C):0<=cw f:=dw λt=>u3 (f t)
lemma iF(g z:C->C){L r k:C} (aR:0<L)(y:0< r)(x:0<=k)(j:N):K L j*cw (O g z L k r j) =(1/r)*(∫t:I j->C,H (aO g k) j t*z (G t)^2):=by
 unfold cw;rw[<-dv,<-dv];exact du (Filter.Eventually.of_forall (l9 g z aR y x j))
lemma jN(g z:C->C){L r k:C} (aR:0<L)(y:0< r)(x:0<k)(j:N):K L j*cw (λt=>O g z L k r j t +aZ (O g z L k r (j+1)) t) =(1/r)*(∫t:I j->C,H (aO g k) j t *bR g z L k j (G t)^2):=by
 unfold cw;rw[<-dv,<-dv];exact du (Filter.Eventually.of_forall (kM g z aR y x j))
lemma j9(g z:C->C){L r k:C} (aR:0<L)(y:0< r)(u:0<k)(j:N)(t:I j->C):K L j*(aZ (O g z L k r (j+1)) t)^2 =(1/r)*(H (aO g k) j t *((h3 (((j:C)+1)/k)/h3 L) *bY g z k (G t))^2):=by
 let w:h3 (K L j) *aZ (O g z L k r (j+1)) t= - (((-1:C)^j/h3 r)*bC g k j t *((h3 (((j:C)+1)/k)/h3 L) *bY g z k (G t))):=by
  calc
   _=h3 (K L j)*(O g z L k r j t +aZ (O g z L k r (j+1)) t) -h3 (K L j)*O g z L k r j t:=by ring
   _=_:=by
    rw[e6 g z aR u y,d5 g z aR y]
    unfold bR;ring
 let h:=jk (λx:C=>x^2) w;rw[q3,h1 (e5 aR j).le,neg_sq] at h
 let v:(((-1:C)^j/h3 r)*bC g k j t)^2 =(1/r)*H (aO g k) j t:=by
  rw[q3,kE,h1 y.le,gO g u.le,kD]
 rw[q3,v] at h;simpa[ks] using h
lemma jt{g z:C->C}{L k:C} (aR:0<L)(f:0<k)(d:F g)(w:D g) (y:∀u,0<=g u)(t:(∫u,g u)=h3 L) (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1) (j:N)(r:(j:C)+1<=k)(s:C):0<=(h3 (((j:C)+1)/k)/h3 L)*bY g z k s/\
 (h3 (((j:C)+1)/k)/h3 L)*bY g z k s<=1:=by
 let e:0< h3 L:=C.sqrt_pos.mpr aR
 let c:=g5 y cV k s;let v:=gT d w bU y cO k s;rw[t] at v;let x:0<=h3 (((j:C)+1)/k)/h3 L:=by positivity
 refine⟨kz x c,?_⟩
 calc
  _<=(h3 (((j:C)+1)/k)/h3 L)*h3 L:=kw v x
  _=h3 (((j:C)+1)/k):=Qp _ e.ne'
  _<=1:=(nq).mpr ⟨by norm_num,by simpa using(jy f).mpr r⟩
lemma gW{g z:C->C}{L r k:C} (aR:0<L)(c:0< r)(x:0<k) (v:F g)(y:D g) (h:∀u,0<=g u)(f:(∫u,g u^2)=1)(p:(∫u,g u)=h3 L) (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1) (j:N)(m:(j:C)+1<=k):
 K L j*cw (aZ (O g z L k r (j+1)))<=1/r:=by
 let e:=dH v k;let w:=dM y x.ne';let b:=dK x f;let l:=dG e w j;let P:(I j->C)->C:=λt=>((h3 (((j:C)+1)/k)/h3 L)*bY g z k (G t))^2
 let i:F P:=by apply F.pow;apply F.const_mul;exact(f7 v y bU k).comp (by unfold G;fun_prop)
 let qz:ds (λt:I j->C=>H (aO g k) j t*P t):=by simpa[kt] using bF e w i
 let Y:(∫t:I j->C,H (aO g k) j t*P t)<=1:=by
  rw[<-dL b j];apply zd qz l;intro t;let Z:=jt aR x v y h p bU cV cO j m (G t);let d:P t<=1:=by dsimp[P];nlinarith
  let n:∀u,0<=aO g k u:=λu=>kz x.le (u3 _);simpa[q0] using kw d (dN n j t)
 let a:K L j*cw (aZ (O g z L k r (j+1))) =(1/r)*∫t:I j->C,H (aO g k) j t*P t:=by
  unfold cw;rw[<-dv,<-dv];exact du (Filter.Eventually.of_forall (j9 g z aR c x j))
 rw[a];simpa[q0] using kw Y (ql.mpr c).le
def aW(k r:N):q N:=bi (k-r+1) k
def aY(g z:C->C)(L:C)(k r j:N):(I j->C)->C:=if j∈aW k r then O g z L k r j else 0
def fF(L:C)(k:N) (f:(j:N)->(I j->C)->C):C:=∑j∈dI (k+1),K L j*cw (f j)
def ju(L:C)(k:N) (f:(j:N)->(I j->C)->C):C:=L*∑j∈dI (k+1),K L j *cw (λt=>f j t+aZ (f (j+1)) t)
@[simp] lemma l5 (j:N):cw (0:(I j->C)->C)=0:=by simp[cw]
@[simp] lemma g6 (j:N):aZ (0:(I (j+1)->C)->C)=0:=by
 funext t;simp[aZ]
lemma b9{g z:C->C}{L:C}{k r j:N} (x:j∈aW k r):aY g z L k r j=O g z L k r j:=if_pos x
lemma bD{g z:C->C}{L:C}{k r j:N} (x:j∉aW k r):aY g z L k r j=0:=if_neg x
lemma lT{k r:N}(x:r<=k):(aW k r).card=r:=by simp[aW,eA];omega
lemma jO(k r:N):aW k r⊆dI (k+1):=by
 intro j x;simp[aW,bu,dA] at *
 omega
lemma kd(g z:C->C)(L:C)(k r:N):aY g z L k r 0=0:=by
 apply bD;simp[aW]
lemma jV(g z:C->C)(L:C)(k r:N){j:N}(x:k<j):aY g z L k r j=0:=by
 apply bD;simp only[aW,bu,not_and];exact λ_=>x.not_ge
lemma k8(g z:C->C)(L:C)(k r:N):fF L k (aY g z L k r)=∑j∈aW k r,K L j*cw (O g z L k r j):=by
 unfold fF
 calc
  _=∑j∈aW k r,K L j *cw (aY g z L k r j):=by
   symm;apply dl (jO k r);intro j _ x;rw[bD x,l5,qD]
  _=_:=dU rfl λj x=>by rw[b9 x]
lemma e8{g z:C->C}{L w:C}{k r:N}(aR:0<L)(i:0< r)(m:r<=k) (l:F g)(c:D g) (a:um g⊆Ioi 0)(p:(∫u,g u^2)=1) (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1) (b:∀s≤w,z s=1)(n:(∫u,u*g u^2)<w):
 let d:=w-∫u,u*g u^2;let v:=∫u,(u-∫v,v*g v^2)^2*g u^2
 1-v/((k:C)*d^2)<=fF L k (aY g z L k r)/\fF L k (aY g z L k r)<=1:=by
 dsimp only;have x:0<(r:C):=by exact_mod_cast i
 have t:0<(k:C):=by exact_mod_cast(km i m)
 rw[k8];have Y (j:N):=iF g z aR x t.le j;simp_rw[Y,<-dE];have f:((aW k r).card:C)=(r:C):=by rw[lT m]
 constructor
 ·have y:=df (s:=aW k r) (λj e=>(dS t l c a p bU cV cO b n j
    (by exact_mod_cast(q.mem_Icc.mp e).2)).1)
  simp only[dX,qj,f] at y;have h:=kw y (ql.mpr x).le;simpa only[<-ks,Xg x.ne',qn] using h
 ·have y:=df (s:=aW k r) (λj e=>(dS t l c a p bU cV cO b n j
    (by exact_mod_cast(q.mem_Icc.mp e).2)).2)
  simp only[dX,qj,f,q0] at y;have h:=kw y (ql.mpr x).le;simpa only[Xg x.ne'] using h
lemma jD(g z:C->C)(L:C){k r:N} (Y:0< r)(m:r<=k):ju L k (aY g z L k r)=L *(K L (k-r)*cw (aZ (O g z L k r (k-r+1))) +K L k*cw (O g z L k r k)+∑j∈pq (k-r) k,K L j*cw (λt=>O g z L k r j t +
     aZ (O g z L k r (j+1)) t)):=by
 have l:k-r<k:=by omega
 have h:bi (k-r) k⊆dI (k+1):=by intro j x;have:=(q.mem_Icc.mp x).2;simpa only[dA] using pP this
 let A:N->C:=λj=>K L j*cw (λt=>aY g z L k r j t +aZ (aY g z L k r (j+1)) t)
 have d:∑j∈dI (k+1),A j=∑j∈bi (k-r) k,A j:=by
  symm;apply dl h;intro j x i
  have p:j∉aW k r:=by
   simp only[aW,bu,dA] at *
   omega
  have n:j+1∉aW k r:=by
   simp only[aW,bu,dA] at *
   omega
  simp only[A,bD p,bD n,g6,Pi.zero_apply,uJ]
  change K L j*cw (0:(I j->C)->C)=0;rw[l5,qD]
 have f:bi (k-r) k=insert (k-r) (insert k (pq (k-r) k)):=by ext j;simp only[bu,d2,pr];omega
 have e:k-r∉insert k (pq (k-r) k):=by simp;omega
 have c:k∉pq (k-r) k:=by simp
 have b:k-r∉aW k r:=by simp[aW]
 have s:k-r+1∈aW k r:=by simp only[aW,bu];omega
 have u:k∈aW k r:=by simp only[aW,bu];omega
 have y:k+1∉aW k r:=by simp[aW]
 have pJ:A (k-r)=K L (k-r) *cw (aZ (O g z L k r (k-r+1))):=by
  simp only[A,bD b,b9 s,Pi.zero_apply,uJ]
 have pL:A k=K L k*cw (O g z L k r k):=by simp only[A,b9 u,bD y,g6,Pi.zero_apply,add_zero]
 have a:∑j∈pq (k-r) k,A j=∑j∈pq (k-r) k,K L j*cw (λt=>O g z L k r j t +aZ (O g z L k r (j+1)) t):=by
  apply dU rfl;intro j x
  have v:j∈aW k r:=by
   simp only[aW,bu,pr] at *
   omega
  have w:j+1∈aW k r:=by
   simp only[aW,bu,pr] at *
   omega
  simp only[A,b9 v,b9 w]
 change L*(∑j∈dI (k+1),A j)=_;rw[d,f,ps e,ps c,pJ,pL,a];ring
lemma m6{L:C}(aR:0<L)(k:N)(f:(j:N)->(I j->C)->C):0<=ju L k f:=by
 exact kz aR.le (dj λj _=>kz (e5 aR j).le (nC _))
lemma jE{g z:C->C}{L w B:C}{k r:N}(aR:0<L)(h:0< r)(i:r<=k) (f:F g)(e:D g) (p:um g⊆Ioi 0)(n:∀u,0<=g u) (c:(∫u,g u^2)=1)(l:(∫u,g u)=h3 L) (M:∀u∈um g,u<=B)(X:0<=B)
 (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1)(a:∀s≤w,z s=1)(m:(∫u,u*g u^2)<w)(S:B/(k:C)<=(w-∫u,u*g u^2)/2):
 let d:=w-∫u,u*g u^2;let v:=∫u,(u-∫v,v*g v^2)^2*g u^2
 ju L k (aY g z L k r)<=L*(2/(r:C)+((r:C)/k)^2+4*v/((k:C)*d^2)):=by
 dsimp only;have x:0<(r:C):=by exact_mod_cast h
 have y:0<(k:C):=by exact_mod_cast(km h i)
 let E:=((r:C)/k)^2+4*(∫u,(u-∫v,v*g v^2)^2*g u^2)/((k:C)*(w-∫u,u*g u^2)^2)
 have U:0<=E:=by
  have hv:0<=∫u,(u-∫v,v*g v^2)^2*g u^2:=dw (λu:C=>kz (u3 _) (u3 _))
  dsimp only[E];positivity
 rw[jD g z L h i]
 have Z:=gW aR x y f e n c l
  bU cV cO (k-r) (by exact_mod_cast(show k-r+1<=k by omega))
 have Q:K L k*cw (O g z L k r k)<=1/(r:C):=by rw[iF g z aR x y.le];have P:=(dS y f e p c bU cV cO a m k le_rfl).2;simpa only[q0] using kw P (ql.mpr x).le
 have oF (j:N) (Y:j∈pq (k-r) k):K L j*cw (λt=>O g z L k r j t +aZ (O g z L k r (j+1)) t)<=(1/(r:C))*E:=by
  rw[jN g z aR x y];apply kw _ (ql.mpr x).le
  apply gP aR y x.le f e p n c l
   M X bU cV cO a m S j
  ·exact_mod_cast(show j+1<=k from (q.mem_Ioo.mp Y).2)
  ·have A:k<=(j+1)+r:=by have:=(q.mem_Ioo.mp Y).1;omega
   have T:(k:C)<=((j+1)+r:N):=by exact_mod_cast A
   push_cast at T;linarith
 have b:=df oF;have R:((pq (k-r) k).card:C)<=(r:C):=by exact_mod_cast(show(pq (k-r) k).card<=r by rw[pY];omega)
 simp only[dX,qj] at b
 have pW:(∑j∈pq (k-r) k,K L j*cw (λt=>O g z L k r j t +aZ (O g z L k r (j+1)) t))<=E:=by
  calc
   _<=((pq (k-r) k).card:C)*((1/(r:C))*E):=b
   _<=(r:C)*((1/(r:C))*E):=kx R (kz (ql.mpr x).le U)
   _=E:=by field_simp
 apply kw _ aR.le
 calc
  _<=1/(r:C)+1/(r:C)+E:=jJ (jJ Z Q) pW
  _=_:=by dsimp only[E];ring
def d7{j:N}(f:(I j->C)->C):Prop:=∀(e:ue (I j)) (t:I j->C),f (t ∘ e)=f t
def dO(j:N)(x:C):Set (I j->C):={t | (∀i,0<t i)/\G t<x}
lemma kN{g:C->C}(x:J C ∞ g)(k:C)(j:N):J C ∞ (bC g k j):=by
 unfold bC;fun_prop
lemma k9{g z:C->C} (x:J C ∞ g)(bU:J C ∞ z)(L k r:C)(j:N):J C ∞ (O g z L k r j):=by
 unfold O
 exact(jm.mul (kN x k j)).mul (bU.comp (by unfold G;fun_prop))
lemma kF{g:C->C}(x:D g){k:C}(y:k≠0)(j:N):D (bC g k j):=by
 apply dY (p:=λu:C=>h3 k*g (k*u));exact(x.comp_smul y).mul_left
lemma kO{g:C->C}(x:D g) (z:C->C)(L r:C){k:C}(y:k≠0)(j:N):D (O g z L k r j):=by
 exact((kF x y j).mul_left).mul_right
lemma jW(g:C->C)(k:C)(j:N):d7 (bC g k j):=by
 intro e t;exact hC.prod_comp e (λi=>h3 k*g (k*t i))
lemma ko{j:N}(e:ue (I j))(t:I j->C):G (t ∘ e)=G t:=hC.sum_comp e t
lemma kq(g z:C->C)(L k r:C)(j:N):d7 (O g z L k r j):=by
 intro e t;simp[O,jW g k j e t,ko]
lemma jd{g z:C->C}{L k r U:C} (bU:∀s,U<=s->z s=0)(j:N):uI (O g z L k r j)⊆
  {t | (∀i,k*t i∈uI g)/\G t<=U}:=by
 apply jj
 ·intro t y
  let u:bC g k j t≠0:=by intro h;exact y (by simp[O,h,qD,uL])
  let x:z (G t)≠0:=by intro h;exact y (by simp[O,h,qD])
  refine⟨λi=>Qk ?_,?_⟩
  ·let h:=(q.prod_ne_zero_iff.mp u) i (dC i)
   exact λv=>h (by simp[v])
  ·exact(kn λh=>x (bU _ h)).le
 ·let x:IsClosed {t:I j->C | ∀i,k*t i∈uI g}:=by
   rw[Set.ofPred_forall];exact isClosed_iInter (λi:I j=>(isClosed_tsupport g).preimage (show F (λt:I j->C=>k*t i) by fun_prop))
  let w:IsClosed {t:I j->C | G t<=U}:=isClosed_le (show F (λt:I j->C=>G t) by unfold G;fun_prop) continuous_const
  exact x.inter w
lemma iG{g z:C->C}{L k r U x:C} (w:0<k)(u:uI g⊆Ioi 0)(y:U<x) (bU:∀s,U<=s->z s=0)(j:N):uI (O g z L k r j)⊆dO j x:=by
 intro t c;obtain⟨v,e⟩:=jd bU j c;refine⟨λi=>?_,e.trans_lt y⟩;exact(mul_pos_iff_of_pos_left w).mp (u (v i))
lemma je{g z:C->C}{L U x:C}{k r:N}(f:0<k)(d:J C ∞ g)(v:D g) (c:uI g⊆Ioi 0)(bU:J C ∞ z) (w:U<x)(p7:∀s,U<=s->z s=0)(j:N):J C ∞ (aY g z L k r j)/\D (aY g z L k r j)/\uI (aY g z L k r j)⊆dO j x/\
 d7 (aY g z L k r j):=by
 let y:0<(k:C):=mod_cast f
 by_cases u:j∈aW k r
 ·rw[b9 u]
  exact⟨k9 d bU _ _ _ _,kO v _ _ _ y.ne' _,iG y c w p7 _,kq _ _ _ _ _ _⟩
 ·rw[bD u]
  refine⟨jm,?_,?_,?_⟩
  ·exact D.zero
  ·simp
  ·intro e t
   rfl
def aV(m:N):N:=(m+1)^2
lemma jf(m:N):0<aV m:=by unfold aV;positivity
lemma c7(m:N):m+1<=aV m:=by unfold aV;nlinarith[pd m]
lemma jF:StrictMono aV:=by intro m n x;unfold aV;nlinarith
lemma kA:bf aV bg bg:=jF.tendsto_atTop
lemma dW:bf (λm:N=>((aV m:N):C)⁻¹) bg (qF 0):=(uF.comp kA).inv_tendsto_atTop
lemma d6:bf (λm:N=>(((m+1):N):C)⁻¹) bg (qF 0):=(uF.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
lemma eo(v d:C):bf (λm:N=>v/((aV m:C)*d^2)) bg (qF 0):=by
 let h:=dW.const_mul (v/(d^2));simpa[qD,jq,mul_inv_rev,ks,kt (d^2)⁻¹] using h
lemma kB(m:N):((m+1:N):C)/(aV m:C)=((m+1:N):C)⁻¹:=by
 let x:((m+1:N):C)≠0:=by positivity
 unfold aV;rw[eG];field_simp
lemma g8(L v d:C):bf (λm:N=>L*(2/((m+1:N):C) +(((m+1:N):C)/(aV m:C))^2 +4*v/((aV m:C)*d^2))) bg (qF 0):=by
 have x:=d6.const_mul 2
 have y:=d6.pow 2;have z:=eo (4*v) d;have h:=((x.add y).add z).const_mul L;simp only[kB];simpa only[qD,zero_pow (by decide:2≠0),uJ,jq] using h
lemma jv{g z:C->C}{L w:C} (aR:0<L)(r:F g)(y:D g) (k:um g⊆Ioi 0)(t:(∫u,g u^2)=1) (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1) (j:∀s≤w,z s=1)(e:(∫u,u*g u^2)<w):bf (λm=>fF L (aV m)
  (aY g z L (aV m) (m+1))) bg (qF 1):=by
 let d:=w-∫u,u*g u^2;let v:=∫u,(u-∫v,v*g v^2)^2*g u^2
 let x:=(eo v d).const_sub 1;simp[sub_zero] at x;apply tendsto_of_tendsto_of_tendsto_of_le_of_le x tendsto_const_nhds
 ·intro m
  exact(e8 aR (pB m) (c7 m) r y k t bU cV cO j e).1
 ·intro m
  exact(e8 aR (pB m) (c7 m) r y k t bU cV cO j e).2
lemma jw{g z:C->C}{L w B:C} (aR:0<L)(p:F g)(y:D g) (t:um g⊆Ioi 0)(r:∀u,0<=g u) (e:(∫u,g u^2)=1)(f:(∫u,g u)=h3 L) (a:∀u∈um g,u<=B)(b:0<=B) (bU:F z)(cV:∀s,0<=z s)(cO:∀s,z s<=1)
 (k:∀s≤w,z s=1)(c:(∫u,u*g u^2)<w):bf (λm=>ju L (aV m)
  (aY g z L (aV m) (m+1))) bg (qF 0):=by
 let d:=w-∫u,u*g u^2;let v:=∫u,(u-∫v,v*g v^2)^2*g u^2;let p8:bf (λm=>B/(aV m:C)) bg (qF 0):=by simpa[jq,qD] using dW.const_mul B
 let j:∀ᶠ m in bg,B/(aV m:C)<=d/2:=by exact((Qy.mp p8).2 (d/2) (by dsimp[d];linarith)).mono (λ_ h=>h.le)
 apply squeeze_zero' (Eventually.of_forall λm=>m6 aR _ _)
  _ (g8 L v d)
 filter_upwards[j] with m n
 exact jE aR (pB m) (c7 m) p y t r e f a b bU cV cO k c n
def jX(x:C)(k:N)(f:(j:N)->(I j->C)->C):Prop:=0<k/\(∀j,j<=k->J C ∞ (f j)/\D (f j)/\uI (f j)⊆dO j x/\d7 (f j))/\(∀j,k<j->f j=0)
lemma jP{L x:C}(aR:0<L)(pN:0<x):∃f:(m j:N)->(I j->C)->C,(∀m,jX x (aV m) (f m)/\f m 0=0)/\bf (λm=>fF L (aV m) (f m)) bg (qF 1)/\bf (λm=>ju L (aV m) (f m)) bg (qF 0):=by
 let w:=x/3;let U:=2*x/3;let Q:0<w:=by dsimp[w];positivity
 let e:w<U:=by dsimp[w,U];linarith
 let n:U<x:=by dsimp[U];linarith
 obtain⟨g,mo,y,d,l,h,i,a⟩:=gQ aR Q
 let z:=cZ w U;let bU:J C ∞ z:=k3 w U;let r:∀s,0<=z s:=k4 w U;let c:∀s,z s<=1:=k5 w U;let oG:∀s≤w,z s=1:=λ_ v=>k6 e v
 let p:∀s,U<=s->z s=0:=λ_ v=>kH e v;obtain⟨b,qv⟩:=y.bddAbove;let B:=max b 0;let Z:∀u∈um g,u<=B:=λu k=>(qv (Qk k)).trans (ki b 0)
 let Y:0<=B:=kj b 0;let t:um g⊆Ioi 0:=λ_ k=>d (Qk k);refine⟨λm=>aY g z L (aV m) (m+1),?_,?_,?_⟩
 ·intro m
  refine⟨⟨jf m,?_,?_⟩,kd _ _ _ _ _⟩
  ·intro j _
   exact je (jf m) mo y d bU n p j
  ·intro j S
   exact jV _ _ _ _ _ S
 ·exact jv aR mo.continuous y t h
   bU.continuous r c oG a
 ·exact jw aR mo.continuous y t l h i
   Z Y bU.continuous r c oG a
lemma QG{L x epsilon:C} (aR:0<L)(pN:0<x)(w:0<epsilon):∃k:N,∃f:(j:N)->(I j->C)->C,jX x k f/\f 0=0/\0< fF L k f/\ju L k f/fF L k f<=epsilon:=by
 obtain⟨f,u,z,e⟩:=jP aR pN;let v:∀ᶠ m in bg,0< fF L (aV m) (f m):=(Qy.mp z).1 0 (by norm_num)
 let t:bf (λm=>ju L (aV m) (f m) /fF L (aV m) (f m)) bg (qF 0):=by
  let y:=e.div z (by norm_num:(1:C)≠0);rw[zero_div] at y;exact y
 let pO:=(Qy.mp t).2 epsilon w;obtain⟨m,qA,qB⟩:=(v.and pO).exists;exact⟨aV m,f m,(u m).1,(u m).2,qA,qB.le⟩
end
section
open Set Asymptotics
open scoped Classical
section lA
open scoped FourierTransform SchwartzMap
variable {V:Type*}[hS V][hJ C V]
 [hI C V] [hO V] [h8 V]
end lA
end
section
open Set Asymptotics
open scoped Classical
section lV
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*}[hS V][hJ C V]
 [hI C V] [hO V] [h8 V]
open LineDeriv
end lV
end
section
open Set Asymptotics
open scoped Classical
section m7
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*}[hS V][hJ C V]
 [hI C V] [hO V] [h8 V]
end m7
section kQ
variable {V:Type*}[hS V][hJ C V]
 [hI C V] [hO V] [h8 V]
end kQ
open Topology
open scoped Convolution ContDiff Pointwise
end
section
open Set Asymptotics
open scoped Classical
open Topology
open scoped Convolution ContDiff Pointwise
section lX
variable {V W:Type*}[hS V][hU C V]
 [hS W] [hU C W]
end lX
end
section
end
section
open Complex Filter Topology Finset
end
end
end Weights
namespace Sampling
-- Credit: @ddanila
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00d8df809767a9a347deeeb4b90f00b479a04221/proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard.R3.H4.lean
-- Adapted from the nine-block proof by kent234535 (https://lefttosolve.com/r/156201).
-- Banks, Freiberg and Maynard, Theorem 1.1, https://arxiv.org/abs/1404.5094
/- 以下相邻素数选择和取子列论证改编自本题 R2.H1.R1.H1.R1 和 R2.H1.R1
（@bigdegenenergy，基于 @strantalis 的工作）。 -/
open _root_ renaming Real->Z,Fin->O,Nat->U,StrictMono->Z4
open Filter Real Erdos5 Finset
open scoped Topology
namespace NineBlocks
def Zf:Prop:=∀(B:Z),2<=B->∀(J:U) (T:Finset (O J)),T.card=9->∀ᶠ X:U in bg,
  let h:=⌊100/B^2*nn X⌋₊
  ∃m∈bk X (2*X),(∀b:O J,∀u:O h,p1 (m+(b.val*h+u.val))->b∈T)/\∃b c:O J,b≠c/\(∃u:O h,p1 (m+(b.val*h+u.val)))/\∃v:O h,p1 (m+(c.val*h+v.val))
lemma Zm{K:U}(h:O 9× O K->U)(n z:U) (bounds:∀a,h a<z)(order:∀a b,a.1<b.1->h a<h b) (exhaust:∀u:U,0<u->u<z->(n+u).Prime->∃a,h a=u) (occupied:∃a b,a.1<b.1/\(n+h a).Prime/\(n+h b).Prime):
 ∃(a b:O 9× O K) (t:U),a.1<b.1/\p4 p1 t=n+h a/\p4 p1 (t+1)=n+h b:=by
 classical
 let P (l:U):=∃(a b:O 9× O K),a.1<b.1/\(n+h a).Prime/\(n+h b).Prime/\h b-h a=l
 let ex:∃l,P l:=by obtain⟨a,b,lt,pa,pb⟩:=occupied;exact⟨_,a,b,lt,pa,pb,rfl⟩
 obtain⟨a,b,lt,pa,pb,gap⟩:=Nat.find_spec ex;let ab:=order a b lt;let bt:=bounds b;let t:=Nat.count p1 (n+h a);let q:=p4 p1 (t+1)
 let first:p4 p1 t=n+h a:=Nat.nth_count pa;let lower:n+h a<q:=first ▸ pM pA t.lt_succ_self
 let upper:q<=n+h b:=by by_contra! off;let le:=Nat.le_nth_of_lt_nth_succ off pb;omega
 refine⟨a,b,t,lt,first,le_antisymm upper ?_⟩;by_contra! mid;let eq:n+(q-n)=q:=by omega
 obtain⟨u,x⟩:=exhaust (q-n) (by omega) (by omega) (by rw[eq];exact pF (t+1))
 let pu:(n+h u).Prime:=by rw[x,eq];exact pF _
 by_cases ub:u.1<b.1
 ·let shorter:h b-h u<pe ex:=by omega
  exact(pZ ex shorter) ⟨u,b,ub,pu,pb,rfl⟩
 ·let au:a.1<u.1:=km lt (le_of_not_gt ub)
  let shorter:h u-h a<pe ex:=by omega
  exact(pZ ex shorter) ⟨a,u,au,pa,pu,rfl⟩
lemma Zn(J:U)(w:0<J)(y:Z)(v:0<y):∀ᶠ N:U in bg,(J:Z)*y*log N<=N:=by
 have z:0<(J:Z)*y:=mul_pos (by exact_mod_cast w) v
 have k:=uF.eventually (isLittleO_log_id_atTop.bound (one_div_pos.mpr z))
 filter_upwards[k,bh 2] with N x u
 have j:0<log (N:Z):=ek (by exact_mod_cast u)
 simp only[en,id_eq,j1 j.le,j1 (eC (α:=Z) N)] at x;rw[one_div,le_inv_mul_iff₀ z] at x;exact x
set_option maxHeartbeats 500000 in
lemma ZC{v x:Z}(y:0<x)(w:10*x<=v) (z:O 9->Z)(pos:∀i,0<=z i)(r:O 9->U) (j:∀i,r i=⌊z i/x⌋₊ + i.val)(J:U)(k:∀i,r i<J) (N K:U)(u:0<log (N:Z))(e:(J:Z)/x<=log N) (s:(K:Z)<=x*log N)(t:x*log N<(K:Z)+1)
 (a:O 9× O K):
 |((r a.1*K+a.2.val:U):Z)/log N-z a.1|<=v:=by
 let h:=λa:O 9× O K=>r a.1*K+a.2.val;let i:=a.1
 let g:z i<=((r i:Z)+1)*x:=by let h:=(k0 y).mp (eQ (z i/x));rw[j];push_cast;linarith only[h,y,mul_nonneg (eC (α:=Z) i.val) y.le]
 let f:((r i:Z)+1)*x<=z i+v:=by
  let h:=(kh y).mp (eL (div_nonneg (pos i) y.le));let n:(i.val:Z)<=8:=mod_cast(by omega:i.val<=8)
  rw[j];push_cast;linarith only[h,w,y,kx n y.le]
 let b:(r i:Z)<=J:=mod_cast(k i).le
 let q:(J:Z)<=x*log N:=by rw[mul_comm];exact(jx y).mp e
 let c:(r i:Z)*K<=h a:=mod_cast(p6 (r i*K) a.2.val)
 let d:(h a:Z)<=((r i:Z)+1)*K:=by
  let p:h a<=(r i+1)*K:=by rw[p5];exact pE a.2.isLt.le _
  exact_mod_cast p
 change |(h a:Z)/log N-z i|<=v;rw[hm,le_sub_iff_add_le,sub_le_iff_le_add,kh u,jx u];constructor
 ·nlinarith only[kx g u.le,c,kw t.le (eC (α:=Z) (r i)),b,q,kx w u.le,mul_pos y u]
 ·nlinarith only[d,kx f u.le,kw s (show(0:Z)<=r i+(1:Z) by positivity)]
lemma Zo(y:O 9->Z)(w:Z) (J K N n:U)(e:O 9->O J)(Q:Z4 e) (S:N<n)(k:n<=2*N)(R:J*K<=N) (ex:∀b:O J,∀u:O K,(n+(b.val*K+u.val)).Prime->b∈univ.image e)
 (blocks:∃b c:O J,b≠c/\(∃u:O K,(n+(b.val*K+u.val)).Prime)/\∃v:O K,(n+(c.val*K+v.val)).Prime)(s:∀a:O 9× O K,|(((e a.1).val*K+a.2.val:U):Z)/log N-y a.1|<=w):
 ∃(i j:O 9) (t:U),i<j/\N<=p4 p1 t/\p4 p1 t<=3*N/\
  |(primeGap t:Z)/log N-(y j-y i)|<=2*w:=by
 classical
 let r (i):=(e i).val;let h:=λa:O 9× O K=>r a.1*K+a.2.val
 have bounds (a:O 9× O K):h a<J*K:=by apply km _ (p2 K (e a.1).isLt);rw[p5];exact pG a.2.isLt _
 have order (a b:O 9× O K) (g:a.1<b.1):h a<h b:=by apply km _ (p6 (r b.1*K) b.2.val);apply km _ (p2 K (Q g));rw[p5];exact pG a.2.isLt _
 have exhaust (u:U) (_:0<u) (uz:u<J*K) (pu:(n+u).Prime):∃a,h a=u:=by
  let d:0<K:=Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt uz)
  let b:O J:=⟨u/K,(Nat.div_lt_iff_lt_mul d).mpr uz⟩;let i:O K:=⟨u%K,Nat.mod_lt _ d⟩;let f:b.val*K+i.val=u:=by exact Nat.div_add_mod' u K
  let Y:=ex b i (by rw[f];exact pu);obtain⟨j,_,x⟩:=d1.mp Y;exact⟨(j,i),by change(e j).val*K+i.val=u;rw[x,f]⟩
 let occupied:∃a b:O 9× O K,a.1<b.1/\(n+h a).Prime/\(n+h b).Prime:=by
  obtain⟨b,c,m,⟨i,z⟩,⟨j,x⟩⟩:=blocks;obtain⟨p,_,rfl⟩:=d1.mp (ex b i z)
  obtain⟨q,_,rfl⟩:=d1.mp (ex c j x);rcases lt_or_gt_of_ne (show p≠q from λe=>m (by rw[e])) with l|l
  ·exact⟨(p,i),(q,j),l,z,x⟩
  ·exact⟨(q,j),(p,i),l,x,z⟩
 have approx (a:O 9× O K):|(h a:Z)/log N-y a.1|<=w:=s a;obtain⟨a,b,t,ab,first,second⟩:=Zm h n (J*K) bounds order exhaust occupied;let k:=order a b ab
 refine⟨a.1,b.1,t,ab,by omega,by have:=bounds a;omega,?_⟩;let value:primeGap t=h b-h a:=by unfold primeGap;rw[first,second];omega
 rw[value,pX k.le,sub_div];let ea:=hm.mp (approx a);let eb:=hm.mp (approx b);apply hm.mpr;constructor <;> linarith
set_option maxHeartbeats 650000 in
lemma Zq(grid:Zf)(y:O 9->Z) (pos:∀i,0<=y i)(mono:Monotone y)(z:Z)(tol:0<z):∀ᶠ N:U in bg,∃(i j:O 9) (t:U),i<j/\N<=p4 p1 t/\p4 p1 t<=3*N/\
  |(primeGap t:Z)/log N-(y j-y i)|<=2*z:=by
 classical
 obtain⟨B,d⟩:=exists_gt (max (2:Z) (1000/z));let Q:2<B:=(le_max_left _ _).trans_lt d;let x:=100/B^2;let c:0<x:=by unfold x;positivity
 let s:10*x<=z:=by
  let w:1000/z<B:=(le_max_right _ _).trans_lt d
  rw[k0 tol] at w;unfold x;rw[<-mul_div_assoc,jx (by positivity)];nlinarith only[w,kx (show B<=B^2 by nlinarith) tol.le]
 let r (i:O 9):=⌊y i/x⌋₊ + i.val
 let h:Z4 r:=by
  intro i j u
  exact Nat.add_lt_add_of_le_of_lt (Nat.floor_mono (div_le_div_of_nonneg_right (mono u.le) c.le)) u
 let J:=r (wF 8)+1;let A:0<J:=pB _;let e (i:O 9):O J:=⟨r i,pP (h.monotone (O.le_last i))⟩
 let g:Z4 e:=λ_ _ ij=>h ij;let T:=univ.image e;let R:T.card=9:=by unfold T;rw[card_image_of_injective _ g.injective,card_univ,nt]
 let X:=grid B Q.le J T R;let Y:bf (λN:U=>log N) bg bg:=h5.comp uF
 let k:=Zn J A x c
 filter_upwards[X,k,Y.eventually (bh ((J:Z)/x)),bh 2] with N v k m S
 let K:=⌊x*log N⌋₊;obtain⟨n,H,ex,blocks⟩:=v
 obtain⟨l,q⟩:=mem_Ioc.mp H;let b:0<log (N:Z):=ek (mod_cast S);let f:(K:Z)<=x*log N:=eL (by positivity)
 let p:x*log N<(K:Z)+1:=eQ _;let F:J*K<=N:=by let w:=kw f (eC (α:=Z) J);rw[<-mul_assoc] at w;exact_mod_cast w.trans k
 exact Zo y z J K N n e g l q F ex blocks (ZC c s y pos r (λ_=>rfl) J (λi=>(e i).isLt) N K b m f p)
/-- On a linear size interval, replacing log N by the logarithm of the
lower prime has asymptotically no effect. -/
lemma ZB(N p:U->U)(big:bf N bg bg)(two:∀k,2<=N k) (lo:∀k,N k<=p k)(y:∀k,p k<=3*N k):bf (λk=>log (p k:Z)/log (N k:Z)) bg (𝓝 1):=by
 let diverge:bf (λk=>log (N k:Z)) bg bg:=h5.comp (uF.comp big)
 let err:bf (λk=>log (3:Z)/log (N k:Z)) bg (𝓝 0):=uE.div_atTop diverge
 let ub:=(uE (x:=(1:Z))).add err;apply tendsto_of_tendsto_of_tendsto_of_le_of_le uE (by simpa using ub)
 ·intro k
  let nk:(1:Z)<N k:=mod_cast(two k)
  exact(kh (ek nk)).mpr (by simpa using log_le_log (by linarith) (mod_cast lo k))
 ·intro k
  let nk:(1:Z)<N k:=mod_cast(two k)
  let pk:(0:Z)< p k:=km (by linarith:(0:Z)<N k) (mod_cast lo k);let q:(p k:Z)<=3*(N k:Z):=mod_cast y k
  let v:=log_le_log pk q
  rw[log_mul (by norm_num) (by linarith)] at v;let logs:=ek nk;apply(jx logs).mpr;rw[add_mul,one_mul,div_mul_cancel₀ _ logs.ne'];linarith
lemma ZD(grid:Zf)(z:O 9->Z)(pos:∀i,0<=z i)(mono:Monotone z):∃i j,i<j/\∃n:U->U,Z4 n/\bf (λk=>(primeGap (n k):Z)/log (p4 p1 (n k)))
   bg (𝓝 (z j-z i)):=by
 classical
 let w (k:U):Z:=1/((k:Z)+1)
 have samples (k:U):∃(N:U) (i j:O 9) (t:U),2<=N/\k<=N/\k<=t/\i<j/\N<=p4 p1 t/\p4 p1 t<=3*N/\
  |(primeGap t:Z)/log N-(z j-z i)|<=2*w k:=by
  have evt:=Zq grid z pos mono (w k) (by dsimp[w];positivity)
  obtain⟨N,h⟩:=(evt.and (bh (max 2 (max k (p4 p1 k))))).exists
  obtain⟨i,j,t,ij,lo,e,error⟩:=h.1;have bigger:=h.2;have bound:p4 p1 k<=p4 p1 t:=by omega
  exact⟨N,i,j,t,by omega,by omega,(Nat.nth_le_nth pA).mp bound,ij,lo,e,error⟩
 choose N i j t two Nk tk ij lower upper error using samples
 let pair (k:U):=(i k,j k);obtain⟨v,inf⟩:=Finite.exists_infinite_fiber pair;have infiniteFiber:{k | pair k=v}.Infinite:=Set.infinite_coe_iff.mp inf
 let y:=p4 (λk=>pair k=v);have monoφ:Z4 y:=pM infiniteFiber
 have fixed (k:U):pair (y k)=v:=Nat.nth_mem_of_infinite infiniteFiber k;have fixed_i (k:U):i (y k)=v.1:=congrArg Prod.fst (fixed k)
 have fixed_j (k:U):j (y k)=v.2:=congrArg Prod.snd (fixed k);have incr:v.1<v.2:=by simpa only[fixed_i,fixed_j] using ij (y 0)
 have vanishes:bf (λk=>2*w (y k)) bg (𝓝 0):=by
  simpa only[w,uo,mul_zero] using(uE (x:=(2:Z))).mul ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=Z)).comp monoφ.tendsto_atTop)
 have gap:bf (λk=>(primeGap (t (y k)):Z)/log (N (y k))) bg (𝓝 (z v.2-z v.1)):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (λ_=>dist_nonneg) _ vanishes;intro k;simpa only[nm,fixed_i,fixed_j] using error (y k)
 have big:=tendsto_atTop_mono Nk tendsto_id
 have scale:=(ZB N (λk=>p4 p1 (t k)) big two lower upper).comp monoφ.tendsto_atTop;have limit:=gap.div scale (by norm_num:(1:Z)≠0)
 have normalized:bf (λk=>(primeGap (t (y k)):Z) /log (p4 p1 (t (y k)))) bg (𝓝 (z v.2-z v.1)):=by
  rw[div_one] at limit;apply limit.congr;intro k;have r:(1:Z)<N (y k):=by exact_mod_cast two (y k)
  change(_/log (N (y k)))/(_/log (N (y k)))=_;field_simp[ne_of_gt (ek r)]
 obtain⟨c,monoψ,monoIndex⟩:=strictMono_subseq_of_id_le (u:=λk=>t (y k)) (λk=>(monoφ.id_le k).trans (tk (y k)))
 exact⟨v.1,v.2,incr,_,monoIndex,normalized.comp monoψ.tendsto_atTop⟩
-- Credit: @bigdegenenergy
end NineBlocks
end Sampling
namespace Grid
-- Credit: @ddanila
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00d8df809767a9a347deeeb4b90f00b479a04221/proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard.R3.H3.lean
-- Adapted from the nine-block proof by kent234535 (https://lefttosolve.com/r/156200).
-- Banks, Freiberg and Maynard, Theorem 1.1, https://arxiv.org/abs/1404.5094
/-!
## 九个指定区间中的素数
将每个长度为 ⌊δ log X⌋ 的区间赋予一个系数。目标区间用 1-B，其余区间用 1。
把平滑函数族对应的筛权在所有位置子集上求和，每一项乘以该子集的系数积。
对普通二次矩、标记一个素数的二次矩和额外筛去一个位置的二次矩分别取极限。
在素数位置，删去该位置等价于将函数族替换为 shiftF。由此用平方非负性
得到单个区间的得分上界。九个目标区间的总得分超过总质量及区间外的误差时，
至少两个目标区间含有素数，且它们之间的其余素数都在目标区间内。
-/
noncomputable section
open Filter renaming eventually_gt_atTop->zB
open MeasureTheory renaming IntegrableOn->zD,integral_indicator->zM,setIntegral_eq_integral_of_forall_compl_eq_zero->zZ,setIntegral_le_integral->z0,norm_integral_le_integral_norm->z1,volume->z2
open _root_ renaming Real->O,Fin-> o,Nat->Z,Complex->W,Finset->N,Int->D,Fintype->Y,ContDiff->G,Setoid->Zb,HasCompactSupport->Zc,ZMod->Zl,Quotient->Zq,Squarefree->Zr,SchwartzMap->Zu,primorial->ZR,true_and->Q5,List->Q9,DecidableEq->QF,Subtype->QH,fderiv->QJ,Sum->QU,MeasurableEquiv->XK,insert->Y6,ContinuousLinearMap->Yu,HasProd->Yv,subset_tsupport->YO,MeasurableSet->J8x,PiLp->Ac,finSumFinEquiv->Ad,smul_apply->Ap,norm_inv->Bo,norm_prod->Bs,pow_mul->Bt,zpow_neg_one->Bu,add_apply->BM,continuous_apply->BO,one_div->Dc,zpow_one->Df,FourierTransform->DP,Module->DR,mul_ne_zero_iff->Eh,norm_sub_norm_le->Ej,pow_add->Em,squeeze_zero'->Eu,tendsto_finsetSum->Ev,tendsto_rpow_neg_atTop->Ex,abs_zero->Fa,add_sub_cancel_left->Fb,gt_mem_nhds->Fj,isLittleO_log_rpow_rpow_atTop->Fz,map_sum->FE,neg_neg->FG,LinearMap->Jf,add_div->Ji,contDiff_apply->Jp,continuous_norm->Jq,continuous_pi->Jr,iff_true->Kl,inv_nonneg->Kn,not_le->Kv,sub_div->Kz,zero_div->KB,IsCompact->Us,abs_sub_le->Uw,add_sub_cancel->UA,apply_ite->UB,contDiff_pi->UE,integral_complex_ofReal->WA,inv_eq_one_div->WD,inv_inv->WF,inv_ne_zero->WG,inv_pow->WN,ite_mul->WP,lt_add_of_pos_right->WW,map_smul->WY,mul_inv_cancel₀->V3,mul_sub_one->V4,neg_one_pow_eq_or->V5,neg_zero->Va,one_le_div->Vc,primorial_pos->Vi,tsupport_comp_subset->Vo,tsupport_comp_subset_preimage->Vp,zpow_add₀->Vs,zpow_natCast->Vu,Multipliable->Nc,Subsingleton->Ng,abs_sub_le_iff->Nn,continuous_finsetProd->NE,dist_triangle->NF,div_ne_zero->NG,forall_true_left->NI,inv_lt_one₀->Hs,isClosed_closure->Ht,isClosed_iInter->Hu,isClosed_le->Hv,isClosed_tsupport->Hw,le_mul_of_one_le_right->HB,log_riemannZeta_eq->HD,lt_div_iff₀->HE,measurability->HF,measurableSet_Ici->HG,measurable_const->HH,mul_nonpos_of_nonpos_of_nonneg->HI,norm_le_norm_sub_add->HJ,norm_sub_le_norm_sub_add_norm_sub->HL,norm_tsum_le_tsum_norm->HN,real_inner_smul_left->HY,sub_sub_cancel->T7,sub_sub_cancel_left->Ta,summable_finsetProd_of_summable_nonneg->Td,summable_of_sum_le->Te,tendsto_inv_atTop_zero->Tg,tendsto_of_tendsto_of_tendsto_of_le_of_le'->Th,true_imp_iff->Tl,tsum_eq_sum->Tm,tsum_fintype->Tn,tsum_nonneg->Tp,tsum_subtype->Tq,tsupport_add->Tr
section
/- 分析引理改编自 OpenAI, OAI.NumberTheory.PrimeGaps (github.com/openai/math,
Apache License 2.0), via lefttosolve2/open-math-agents,
proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H3.lean.
保留原引理的缩写。下文将区间求和改为带权分块求和。 -/
open ArithmeticFunction renaming vonMangoldt_apply_prime->KC,isMultiplicative_zeta->Vz,moebius_ne_zero_iff_squarefree->Ě,moebius_apply_prime->ě,isMultiplicative_moebius->Ĝ
open ArithmeticFunction.IsMultiplicative renaming prod_primeFactors->Ty,map_prod->TA
open Complex renaming ofReal_zero->X8,I->QS,ofReal_inv->EP,re_sum->zd,exp_sum->J1,natCast_log->KW,neg_im->Ug,ofReal_intCast->VU,ofReal_prod->N5,div_re->Ċ
open Filter.Eventually renaming of_forall->KG
open Finset renaming sum_coe_sort->Tu,prod_congr->zk,prod_mul_distrib->AT,card_image_of_injective->ED,card_le_card_of_injOn->EE,prod_le_prod->AX,sum_mul_sum->Vw,sum_equiv->zl,sum_product'->Vx,prod_pos->DF,mem_biUnion->FN,mem_image_of_mem->FO,dvd_lcm->DH,prod_const->ET,sum_neg_distrib->FQ,dvd_prod_of_mem->FR,single_le_sum->KH,prod_coe_sort->FS,card_insert_of_notMem->Vy,powersetCard->MN,mem_powerset->KI,sum_Ico_eq_sum_range->MP,ext_iff->KJ,sum_subtype->MR,subset_univ->FW,prod_insert->zm,image_image->FX,card_image_of_injOn->zn,sum_insert->FZ,prod_inv_distrib->KN,prod_le_prod'->KT,card_le_univ->U0,prod_filter->U5,mem_subtype->U8,eq_empty_iff_forall_notMem->VC,sum_ite_eq->MT,sum_le_univ_sum_of_nonneg->VE,sum_fiberwise_of_maps_to->VH,nonempty_iff_ne_empty->VM,prod_subtype_of_mem->VP,prod_ne_zero_iff->VS,card_biUnion_le->TD,card_singleton->VX,sum_singleton->N0,card_image_le->N3,sum_powerset->MU,notMem_erase->MV,prod_le_one->Na,card_le_one->Nb,lcm_insert->Ą,mem_coe->Ē,lcm_dvd->ē,prod->ĩ,ext->Į
open Fintype renaming mem_piFinset->Qf,card_fin->Ar,sum_equiv->ML,piFinset->Aa,sum_prod_type->Tv,equivFin->B1,card_perm->Tw,prod_sum->Ub,card_fun->VG,card_congr->N7,sum_mul_sum->ń,prod_equiv->Ņ,ofInjective->ņ,card_subtype_compl->Ň,card_piFinset->ň
open Function renaming comp_apply->Aq,Surjective->AW,support->ŀ,id_def->Ł,Bijective->Ń
open Int renaming natAbs_natCast->Dy,emod_eq_emod_iff_emod_sub_eq_zero->KE,dvd_of_emod_eq_zero->KP,natAbs_dvd_natAbs->KU,natAbs->F4,natAbs_eq_zero->ĉ,natAbs_sub_le->đ,natCast_inj->Ĥ
open List renaming map_map->Un,map_cons->ħ,finRange->Ĩ
open Nat renaming Primes->zq,Prime->ZA,ModEq->QR,modEq_zero_iff_dvd->Au,prod_primeFactors_of_squarefree->EF,primesLE->XJ,cast_add->Ax,mem_primeFactors->AV,div_add_mod->Ay,prime_of_mem_primeFactors->EJ,mod_eq_of_lt->B2,mem_primesLE->B3,mul_comm->B7,mul_le_mul_left->zr,cast_prod->BD,mod_lt->Ba,pos_of_mem_divisors->FP,div_le_div_right->FT,sub_add_cancel->zs,div_mul_le_self->VB,totient_eq_div_primeFactors_mul->VD,coprime_primes->Ua,cast_sub->J5,mul_one->J8,mul_add->J9,add_mod->Jc,eq_of_mul_eq_mul_left->VV,eq_zero_of_dvd_of_lt->VW,add_sub_cancel_left->TF,factorial_ne_zero->MW,add_right_cancel->Ă,primeCounting'->ć,mul_assoc->ĭ,div_self->İ,card_Ioc->ı,add_mul->Ĵ
open Nat.ModEq renaming refl->Ud,add_left_cancel->VL,add_right_cancel'->ľ,add_right_cancel->Ŀ
open Real renaming log->P,summable_one_div_nat_rpow->EG,one_le_exp->BB,exp_sum->zw,add_one_le_exp->U2,isLittleO_log_id_atTop->TC,log_mul->TE,exp_le_one_iff->Ā,exp_nat_mul->Ď,log_prod->Ħ,log_inv->Ĭ
open Set renaming range->ZB,indicator_of_notMem->At,indicator_of_mem->Av,mem_univ->BC,mem_ofPred_eq->KM,mem_range->MS,countable_univ->U9,mem_range_self->ą,ofPred_forall->č,mem_preimage->Ġ,not_subset->ĥ,indicator->ī,mem_Icc->ĳ,mem_pi->ĵ,univ->ļ
open ZMod renaming chineseRemainder->DC,val_natCast->Č
open Filter MeasureTheory
open scoped Topology ContDiff Classical
open Set Asymptotics Topology
open scoped Convolution Pointwise
section
def Zg(n:Z):O:=if ZA n then P n else 0
def Zk(X:Z)(f:Z->O):O:=(∑m∈bk X (2*X),f m)/(X:O)
def Fg(X:Z)(B:N Z)(m:Z):O:=(∑b∈B,Zg (m+b))/P (X:O)
def aD(lam:O)(X:Z):Z:=⌊lam*P (X:O)⌋₊
lemma b9{X:Z}(x:2<=X):0<P (X:O):=ek (mod_cast(show 1<X by omega))
lemma Ey(n:Z):0<=Zg n:=by
 by_cases x:ZA n
 ·simp[Zg,kY x]
  exact(b9 x.two_le).le
 ·simp[Zg,x]
lemma S9(n:Z):0<Zg n↔ZA n:=by
 by_cases x:ZA n
 ·simp[Zg,x,Kl]
  exact b9 x.two_le
 ·simp[Zg,x]
lemma kF{lam:O}(c8:0<=lam){X:Z}(x:2<=X):(aD lam X:O)<=lam*P (X:O):=eL (kz c8 (b9 x).le)
lemma Jy(lam:O)(c8:0<lam):∀ᶠ X:Z in bg,aD lam X<=X:=by
 have v:=uF.eventually (TC.bound (by positivity:0<1/lam))
 filter_upwards[v,bh 2] with X x y
 have u:=b9 y;simp only[en,id_eq,j1 u.le,j1 (show(0:O)<=(X:O) from eC X)] at x
 have z:lam*P (X:O)<=(X:O):=by
  calc
   lam*P (X:O)<=lam*((1/lam)*(X:O)):=kw x c8.le
   _=(X:O):=by field_simp
 exact_mod_cast(kF c8.le y).trans z
def e6{x:Type*}(X:Z)(d:x->Z):x->O:=λi=>P (d i:O)/P (X:O)
def aV{x:Type*}[Y x](X:Z)(F:(x->O)->O)(d:x->Z):O:=(∏i,(b2 (d i):O))*F (e6 X d)
def aO{x:Type*}[Y x][QF x](X:Z)(F:(x->O)->O)(m:Z)(b:x->Z):O:=∑d∈Aa (λi=>(m+b i).divisors),aV X F d
def eo{x:Type*}[Y x](F:(x->O)->O)(Z9:O):Prop:=∀v:x->O,(∀i,0<=v i)->Z9<∑i,v i->F v=0
lemma gY{x:Type*}[Y x]{X:Z}{F:(x->O)->O}{d:x->Z}:aV X F d≠0↔(∀i,Zr (d i))/\F (e6 X d)≠0:=by
 simp[aV,Eh,VS,dC,NI,Int.cast_ne_zero,Ě]
lemma kP{x:Type*}{X:Z}(y:2<=X){d:x->Z}(z:∀i,0<d i)(i:x):0<=e6 X d i:=by
 exact k2 (ej (mod_cast z i)) (b9 y).le
lemma q5{x:Type*}[Y x]{X:Z}(y:2<=X){F:(x->O)->O}{Z9:O} (cD:eo F Z9){d:x->Z}(z:∀i,0<d i) (j:F (e6 X d)≠0):((∏i,d i:Z):O)<=eY (Z9*P (X:O)):=by
 let v:∑i,e6 X d i<=Z9:=by by_contra! u;exact j (cD _ (kP y z) u)
 let w:∑i,P (d i:O)<=Z9*P (X:O):=by apply(jx (b9 y)).mp;simpa[e6,dZ] using v
 calc
  ((∏i,d i:Z):O)=eY (∑i,P (d i:O)):=by rw[zw,BD];apply zk rfl;intro i _;exact(ee (mod_cast z i)).symm
  _<=eY (Z9*P (X:O)):=ed.mpr w
lemma vT{x:Type*}[Y x]{X:Z}(w:2<=X){F:(x->O)->O}{Z9:O} (cD:eo F Z9){d:x->Z}(y:∀i,0<d i) (v:F (e6 X d)≠0)(i:x):d i<=⌊eY (Z9*P (X:O))⌋₊:=by
 let u:0<∏i,d i:=DF λi _=>y i;let z:d i<=∏i,d i:=eP u (FR _ (dC i))
 exact(eN (ef _).le).mpr ((mod_cast z:(d i:O)<=((∏i,d i:Z):O)).trans (q5 w cD y v))
lemma uO{x:Type*}[Y x](X:Z)(F:(x->O)->O)(d:x->Z):
 |aV X F d|<=|F (e6 X d)|:=by
 rw[aV,ho,N.abs_prod]
 let y:(∏i,|(b2 (d i):O)|)<=1:=by
  apply Na
  ·intro i _
   exact j0 _
  ·intro i _
   exact_mod_cast(b0 (n:=d i))
 simpa using kx y (j0 (F (e6 X d)))
lemma Ob{y:Type*}[Y y][QF y]{X:Z}(w:2<=X){F:(y->O)->O}{Z9:O} (cD:eo F Z9)(m:Z)(j:0< m)(b:y->Z):aO X F m b=∑d∈(Aa (λ_:y=>bi 1 ⌊eY (Z9*P (X:O))⌋₊)).filter
   (λd=>∀i,d i∣m+b i),aV X F d:=by
 unfold aO;symm;apply dl
 ·intro d x
  let Ym:=Qf.mp (d0.mp x).1;let WB:=(d0.mp x).2;apply Qf.mpr;intro i;exact eR.mpr ⟨WB i,by omega⟩
 ·intro d x Uq
  by_contra u;let Ao:∀i,0<d i:=by intro i;let z:=Qf.mp x i;exact FP z
  let v:=(gY.mp u).2;apply Uq;apply d0.mpr;refine⟨Qf.mpr (λi=>?_),λi=>?_⟩
  ·exact bu.mpr ⟨Ao i,vT w cD Ao v i⟩
  ·exact(eR.mp (Qf.mp x i)).1
def dY(X q c:Z):N Z:=(bk X (2*X)).filter λm=>m % q=c
lemma vV(X:Z){q c:Z}(y:0<q)(r:c<q):
 |((dY X q c).card:O)-(X:O)/(q:O)|<=2:=by
 let Oa:(dY X q c).card<=(bi (X/q) ((2*X)/q)).card:=by
  apply EE (λm=>m/q)
  ·intro m u
   obtain⟨SM,v⟩:=d0.mp u;obtain⟨U7,Uj⟩:=bx.mp SM;exact bu.mpr ⟨FT U7.le,FT Uj⟩
  ·intro m u n b z
   let v:=(d0.mp u).2;let e:=(d0.mp b).2;let Ur:=Ay m q;let j:=Ay n q;change m/q=n/q at z;rw[z,v] at Ur;rw[e] at j;omega
 let V6:(pq (X/q) ((2*X)/q)).card<=(dY X q c).card:=by
  apply EE (λk=>q*k+c)
  ·intro k d
   obtain⟨Yz,YA⟩:=N.mem_Ioo.mp d
   let t:=Ba X y;let Xm:=Ba (2*X) y;let WC:=Ay X q;let V7:=Ay (2*X) q;change q*k+c∈dY X q c;simp[dY,d0,bx];refine⟨⟨?_,?_⟩,?_⟩
   ·let x:=zr q (show X/q+1<=k by omega)
    simp[J9,J8] at x;omega
   ·let x:=zr q (show k+1<=(2*X)/q by omega)
    simp[J9,J8] at x;omega
   ·simp[Jc,B2 r]
  ·intro k _ l _ z
   exact VV y (Ă z)
 rw[eA] at Oa;rw[pY] at V6;let w:X/q<=(2*X)/q:=FT (by omega);let a:(dY X q c).card+X/q<=(2*X)/q+1:=by omega
 let g:(2*X)/q<=(dY X q c).card+X/q+1:=by omega
 let t:=Ba X y
 let Xm:=Ba (2*X) y;let WC:=Ay X q;let V7:=Ay (2*X) q;let VJ:(dY X q c).card*q<=X+2*q:=by let x:=zr q a;rw[B7];simp[J9,J8] at x;omega
 let VK:X<=(dY X q c).card*q+2*q:=by let x:=zr q g;rw[B7];simp[J9,J8] at x;omega
 let S8:(0:O)<q:=mod_cast y
 let VN:((dY X q c).card:O)*q<=(X:O)+2*q:=mod_cast VJ
 let XB:(X:O)<=((dY X q c).card:O)*q+2*q:=mod_cast VK
 let i:((dY X q c).card:O)<=(X:O)/q+2:=by let x:=(kh S8).mpr VN;simpa[Ji,S8.ne'] using x
 let Q:(X:O)/q<=((dY X q c).card:O)+2:=by apply(jx S8).mpr;nlinarith
 exact hm.mpr ⟨by linarith,by linarith⟩
def bD{x:Type*}[Y x](d:x->Z):Z:=dn.lcm d
lemma kS{x:Type*}[Y x]{d:x->Z}(y:∀i,0<d i):0<bD d:=by
 apply eS;exact N.lcm_ne_zero_iff.mpr λi _=>(y i).ne'
lemma q6{x:Type*}[Y x](d:x->Z):bD d∣∏i,d i:=ē λ_ y=>FR d y
lemma O1{x:Type*}[Y x]{d:x->Z} (y:∀i,0<d i):bD d<=∏i,d i:=eP (DF λi _=>y i) (q6 d)
lemma Tf{y:Type*}(s:N y)(d:y->Z)(m c:Z):QR (s.lcm d) m c↔∀i∈s,QR (d i) m c:=by
 constructor
 ·intro h i x
  exact h.of_dvd (DH x)
 ·induction s using br with
  | empty=>intro _;exact Nat.modEq_one
  | @insert a s z ih=>
   intro h;rw[Ą]
   exact Nat.mod_lcm (h a (d4 a s)) (ih λi x=>h i (d3 x))
lemma k7{z:Type*}[Y z](d b:z->Z){c:Z}(y:∀i,d i∣c+b i)(m:Z):(∀i,d i∣m+b i)↔QR (bD d) m c:=by
 rw[bD,Tf];simp[dC,NI];constructor
 ·intro x i
  apply Ŀ (Ud (b i));exact(Au.mpr (x i)).trans (Au.mpr (y i)).symm
 ·intro x i
  exact((x i |>.add_right (b i)).dvd_iff (dvd_refl (d i))).mpr (y i)
def jL{x:Type*}[Y x](d b:x->Z):Prop:=∃c<bD d,∀i,d i∣c+b i
lemma zH{x:Type*}[Y x]{d b:x->Z}(y:∀i,0<d i){m:Z}(z:∀i,d i∣m+b i):jL d b:=by
 refine⟨m % bD d,Ba _ (kS y),?_⟩;apply(k7 d b z _).mpr;simp[QR]
def qE{x:Type*}[Y x](d b:x->Z):Prop:=∀p,ZA p->p∣bD d->∀i j,p∣d i->p∣d j->QR p (b i) (b j)
lemma oB{y:Type*}[Y y]{d b:y->Z}(h:jL d b):qE d b:=by
 obtain⟨c,_,x⟩:=h;intro p _ _ i j u z;apply VL (Ud c)
 exact(Au.mpr (u.trans (x i))).trans (Au.mpr (z.trans (x j))).symm
lemma r5{n k:Z}(u:Zr n)(h:∀p,ZA p->p∣n->p∣k):n∣k:=by
 by_cases x:k=0
 ·simp[x]
 rw[<-EF u,Nat.prod_primeFactors_dvd_iff x];intro p v;obtain⟨y,z,_⟩:=AV.mp v;exact AV.mpr ⟨y,h p y z,x⟩
lemma oC{g:Type*}[Y g]{d b:g->Z}(r:∀i,Zr (d i))(h:qE d b):jL d b:=by
 let Ao:∀i,0<d i:=λi=>eS (r i).ne_zero;let y:={p:Z // p∈(bD d).primeFactors};let v:∀p:y,ZA p.val:=λp=>EJ p.property
 let j:∀p:y,∃i,p.val∣d i:=by
  intro p;let z:=(AV.mp p.property).2.1
  obtain⟨i,_,H⟩:=((v p).prime.dvd_finsetProd_iff d).mp (z.trans (q6 d))
  exact⟨i,H⟩
 choose idx u using j
 let a:y->Z:=λp=>(p.val-b (idx p) % p.val) % p.val
 obtain⟨c,A⟩:=Nat.chineseRemainderOfFinset a (λp:y=>p.val) dn (λp _=>(v p).ne_zero) (by intro p _ q _ z;exact(Ua (v p) (v q)).mpr λR=>z (po R))
 apply zH Ao (m:=c);intro i;apply r5 (r i);intro p w t;let z:p∣bD d:=t.trans (DH (dC i));let x:y:=⟨p,AV.mpr ⟨w,z,(kS Ao).ne'⟩⟩
 let Q:QR p (b (idx x)) (b i):=h p w z (idx x) i (u x) t;let l:QR p c (a x):=A x (dC _);let e:b (idx x) % p< p:=Ba _ w.pos
 let S:QR p (a x+b (idx x)) 0:=by
  change(((p-b (idx x) % p) % p+b (idx x)) % p)=0 % p;rw[Nat.zero_mod,Jc,Nat.mod_mod]
  calc
   ((p-b (idx x) % p) % p+b (idx x) % p) % p =((p-b (idx x) % p)+b (idx x) % p) % p:=by rw[Jc (p-b (idx x) % p) (b (idx x) % p) p,B2 e]
   _=0:=by rw[zs e.le,Nat.mod_self]
 exact Au.mp ((l.add Q.symm).trans S)
lemma n7{x:Type*}[Y x]{d b:x->Z}(y:∀i,Zr (d i)):jL d b↔qE d b:= ⟨oB,oC y⟩
def j6{x:Type*}[Y x](X:Z)(d b:x->Z):N Z:=(bk X (2*X)).filter λm=>∀i,d i∣m+b i
lemma q7{x:Type*}[Y x](X:Z) (d b:x->Z){c:Z}(y:c<bD d)(yD:∀i,d i∣c+b i):j6 X d b=dY X (bD d) c:=by
 ext m;simp only[j6,dY,d0];rw[k7 d b yD,QR,B2 y]
lemma nU{x:Type*}[Y x](X:Z){d b:x->Z}(y:∀i,0<d i)(h:¬ jL d b):j6 X d b = ∅:=by
 apply VC.mpr;intro m z;exact h (zH y (d0.mp z).2)
lemma Nd{y:Type*}[Y y](X:Z){d b:y->Z}(z:∀i,0<d i)(h:jL d b):
 |((j6 X d b).card:O)-(X:O)/(bD d:O)|<=2:=by
 obtain⟨c,x,yD⟩:=h;rw[q7 X d b x yD];exact vV X (kS z) x
lemma qo{z:Type*}[Y z]{d:z->Z}(x:∀i,Zr (d i)):Zr (bD d):=by
 let w:0<bD d:=kS λi=>eS (x i).ne_zero;apply Zr.squarefree_of_dvd (y:=ZR (bD d))
 ·apply ē
  intro i _;apply r5 (x i);intro p v u;apply v.dvd_primorial_iff.mpr;exact eP w (u.trans (DH (dC i)))
 ·exact squarefree_primorial _
lemma DQ{m c a q:Z}(w:0<q) (x:QR q m c)(u:¬ e2 (c+a) q)(y:q< m+a):¬ ZA (m+a):=by
 intro v
 let z:e2 (m+a) q:=v.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt w y)
 apply u;rw[Nat.coprime_iff_gcd_eq_one,<-(x.add_right a).gcd_eq];exact z.gcd_eq_one
def kA{x:Type*}[Y x](d b:x->Z):O:=by
 exact if jL d b then (bD d:O)⁻¹ else 0
lemma JG{y:Type*}[Y y](X:Z){d b:y->Z}(x:∀i,0<d i):
 |((j6 X d b).card:O)-(X:O)*kA d b|<=2:=by
 by_cases h:jL d b
 ·simpa[kA,h,jq] using Nd X x h
 ·simp[kA,h,nU X x h]
lemma Iv{x:Type*}[Y x](X:Z)(s:N (x->Z))(A:(x->Z)->O)(b:x->Z):(∑m∈bk X (2*X),∑d∈s,if ∀i,d i∣m+b i then A d else 0)=∑d∈s,A d*((j6 X d b).card:O):=by
 rw[dT];apply dU rfl;intro d _;rw[<- dc];simp[j6,dX,qj,kt]
lemma KO{x:Type*}[Y x]{X:Z}(u:0<X)(s:N (x->Z))(A:(x->Z)->O) (b:x->Z)(j:∀d∈s,∀i,0<d i):
 |Zk X (λm=>∑d∈s,if ∀i,d i∣m+b i then A d else 0)-∑d∈s,A d*kA d b|<=2/(X:O)*∑d∈s,|A d|:=by
 let y:(0:O)<X:=mod_cast u
 let z:Zk X (λm=>∑d∈s,if ∀i,d i∣m+b i then A d else 0)-∑d∈s,A d*kA d b =(X:O)⁻¹*∑d∈s,A d*(((j6 X d b).card:O) -(X:O)*kA d b):=by
  unfold Zk;rw[Iv];simp[dZ,dE,<-dk];apply dU rfl;intro d _;field_simp[y.ne']
 rw[z,ho,jH (kc.mpr y)]
 let w:|∑d∈s,A d*(((j6 X d b).card:O) -(X:O)*kA d b)|<=2*∑d∈s,|A d|:=by
  apply(bl _ _).trans;rw[dE];apply df;intro d v;rw[ho,kt (2:O)];exact kw (JG X (j d v)) (j0 _)
 calc
  _<=(X:O)⁻¹*(2*∑d∈s,|A d|):=kw w (Kn.mpr y.le)
  _=_:=by ring
def g4(n x:Z):N (o n->Z):=(Aa (λ_:o n=>bi 1 x)).filter λd=>∏i,d i<=x
lemma AG(n x:Z):((g4 (n+1) x).card:O)<=(x:O)*(kI x:O)^n:=by
 let B:=Aa (λ_:o n=>bi 1 x);let A:(o n->Z)->N (o (n+1)->Z):=λe=>(bi 1 (x/∏i,e i)).image λv=>w6 v e
 let y:g4 (n+1) x⊆B.biUnion A:=by
  intro d w;obtain⟨KQ,u⟩:=d0.mp w
  let WE:wq d∈B:=Qf.mpr
   λi=>(Qf.mp KQ) i.succ
  let Ao:∀i,0<d i:=λi=>(bu.mp (Qf.mp KQ i)).1
  let WH:0<∏i:o n,wq d i:=DF λi _=>Ao i.succ;refine FN.mpr ⟨wq d,WE,?_⟩
  apply d1.mpr;refine⟨d 0,bu.mpr ⟨Ao 0,?_⟩,o.cons_self_tail d⟩;apply(Nat.le_div_iff_mul_le WH).mpr;simpa[o.prod_univ_succ,wq] using u
 let z:(g4 (n+1) x).card<= ∑e∈B,x/∏i,e i:=by
  calc
   _<=(B.biUnion A).card:=bn y
   _<=∑e∈B,(A e).card:=TD
   _<=∑e∈B,(bi 1 (x/∏i,e i)).card:=df λ_ _=>N3
   _=_:=by simp[eA,e3]
 calc
  ((g4 (n+1) x).card:O)<= ∑e∈B,((x/∏i,e i:Z):O):=mod_cast z
  _<=∑e∈B,(x:O)/((∏i,e i:Z):O):=df λ_ _=>Nat.cast_div_le
  _=(x:O)*∑e∈B,∏i,(e i:O)⁻¹:=by simp[jq,BD,KN,dE]
  _=(x:O)*(kI x:O)^n:=by congr 1;dsimp[B];rw[N.sum_prod_piFinset _ (λ(_:o n) (a:Z)=>(a:O)⁻¹)];simp[ET,bo,Ar];congr 1;simp[kK,eX,eU,eV]
lemma vW(n x:Z):((g4 (n+1) x).card:O)<=(x:O)*(1+P (x:O))^n:=by
 apply(AG n x).trans;apply kw _ (eC x);apply qq (by simp[kK,eX,eU,eV];exact dj λ_ _=>Kn.mpr (eC _))
 exact kU x
lemma qQ{n X:Z}(y:2<=X){F:(o n->O)->O}{Z9:O}(cD:eo F Z9) (m:Z)(w:0< m)(b:o n->Z):aO X F m b=∑d∈g4 n ⌊eY (Z9*P (X:O))⌋₊,if ∀i,d i∣m+b i then aV X F d else 0:=by
 rw[Ob y cD m w b,<- dc];symm;apply dl
 ·intro d x
  simp only[d0] at x ⊢;exact⟨(d0.mp x.1).1,x.2⟩
 ·intro d x Uq
  by_contra u;simp only[d0] at x;obtain⟨KQ,z⟩:=x;have Ao:∀i,0<d i:=λi=>(bu.mp (Qf.mp KQ i)).1
  have v:=(gY.mp u).2;have j:∏i,d i<=⌊eY (Z9*P (X:O))⌋₊:=(eN (ef _).le).mpr (q5 y cD Ao v)
  exact Uq (d0.mpr ⟨d0.mpr ⟨KQ,j⟩,z⟩)
def kT{n:Z}(X:Z)(F:(o n->O)->O) (Z9:O)(b:o n->Z):O:=∑d∈g4 n ⌊eY (Z9*P (X:O))⌋₊,aV X F d*kA d b
lemma JH{n X:Z}(z:2<=X){F:(o (n+1)->O)->O}{Z9 M:O}(cD:eo F Z9) (c:0<=M)(r:∀v,(∀i,0<=v i)->|F v|<=M) (b:o (n+1)->Z):
 |Zk X (λm=>aO X F m b)-kT X F Z9 b|<=2*M/(X:O)*⌊eY (Z9*P (X:O))⌋₊ *(1+P (⌊eY (Z9*P (X:O))⌋₊:O))^n:=by
 let x:Z:=⌊eY (Z9*P (X:O))⌋₊;let s:=g4 (n+1) x;let u:∀d∈s,∀i,0<d i:=by intro d y i;exact(bu.mp (Qf.mp (d0.mp y).1 i)).1
 let t:Zk X (λm=>aO X F m b) =Zk X (λm=>∑d∈s,if ∀i,d i∣m+b i then aV X F d else 0):=by
  unfold Zk;congr 1;apply dU rfl;intro m q
  exact qQ z cD m (lt_trans (by omega:0<X) (bx.mp q).1) b
 rw[t];let g:=KO (by omega:0<X) s (aV X F) b u
 let e:|Zk X (λm=>∑d∈s,if ∀i,d i∣m+b i then aV X F d else 0) -kT X F Z9 b|<=2/(X:O)*∑d∈s,|aV X F d|:=by
  convert g using 1;congr 2;unfold Zk;congr 1;apply dU rfl;intro m _;apply dU rfl;intro d _
  split_ifs <;> rfl
 apply e.trans
 let w:∑d∈s,|aV X F d|<=(s.card:O)*M:=by
  calc
   _<=∑_d∈s,M:=df λd y=>(uO X F d).trans (r _ (kP z (u d y)))
   _=_:=by simp
 let j:=vW n x;let a:(0:O)<X:=mod_cast(by omega:0<X)
 calc
  2/(X:O)*∑d∈s,|aV X F d|<=2/(X:O)*((s.card:O)*M):=kw w (by positivity)
  _<=2/(X:O)*(((x:O)*(1+P (x:O))^n)*M):=kw (kx j c) (by positivity)
  _=_:=by ring
lemma vE{n X:Z}(r:2<=X) (j:1<=P (X:O)){F:(o (n+1)->O)->O}{Z9 M:O} (i7:0<=Z9)(cD:eo F Z9)(e:0<=M) (w:∀v,(∀i,0<=v i)->|F v|<=M)(b:o (n+1)->Z):
 |Zk X (λm=>aO X F m b)-kT X F Z9 b|<=(2*M*(1+Z9)^n)*(P (X:O))^n*eY (-(1-Z9)*P (X:O)):=by
 let L:=P (X:O);let x:Z:=⌊eY (Z9*L)⌋₊;let t:0<=L:=kl (by norm_num) j
 let y:1<=x:=(eN (ef _).le).mpr (by simpa using O.one_le_exp_iff.mpr (kz i7 t))
 let XF:(0:O)<x:=mod_cast(km pR y)
 let z:(x:O)<=eY (Z9*L):=eL (ef _).le;let Yn:P (x:O)<=Z9*L:=by simpa[eg] using eh XF z
 let XG:0<=P (x:O):=ej (mod_cast y);let W8:1+P (x:O)<=(1+Z9)*L:=by nlinarith
 let u:(0:O)<X:=mod_cast(by omega:0<X)
 apply(JH r cD e w b).trans
 calc
  2*M/(X:O)*(x:O)*(1+P (x:O))^n<=2*M/(X:O)*eY (Z9*L)*((1+Z9)*L)^n:=by
   gcongr
  _=(2*M*(1+Z9)^n)*L^n*eY (-(1-Z9)*L):=by rw[show -(1-Z9)*L=Z9*L-L by ring,O.exp_sub,ee u];rw[q3];ring
def nP(n x q:Z):N (o n->Z):=(Aa (λ_:o n=>bi 1 x)).filter
  λd=>(∀i,Zr (d i))/\bD d=q
lemma FH{q:Z}(x:Zr q):(fM q).card=2^(fN q).card:=by
 rw[Nat.card_divisors x.ne_zero]
 calc
  _=∏_p∈(fN q),(2:Z):=by apply zk rfl;intro p y;let h:=AV.mp y;rw[Nat.factorization_eq_one_of_squarefree x h.1 h.2.1]
  _=_:=by simp
lemma Cv(n x q:Z)(u:0<q):(nP n x q).card<=((fM q).card)^n:=by
 calc
  _<=(Aa (λ_:o n=>(fM q))).card:=by apply bn;intro d z;let y:=(d0.mp z).2;apply Qf.mpr;intro i;apply eR.mpr;exact⟨y.2 ▸ DH (dC i),u.ne'⟩
  _=_:=by simp
lemma yF(n x q:Z)(y:Zr q):(nP n x q).card<=(2^n)^(fN q).card:=by
 let h:=Cv n x q (eS y.ne_zero);rw[FH y,<-Bt,B7,Bt] at h;exact h
def jY{x:Type*}[Y x](d b:x->Z)(a:Z):Prop:=∃c<bD d,(∀i,d i∣c+b i)/\e2 (c+a) (bD d)
def f9{x:Type*}[Y x](d b:x->Z)(a:Z):O:=by
 exact if jY d b a then ((bD d).totient:O)⁻¹ else 0
def gQ(X H q:Z):NNReal:=((dI (H+1))×ˢ (dI q)).sup λac=>if e2 (ac.2+ac.1) q then
   e1 (|(∑m∈dY X q ac.2,Zg (m+ac.1))-(X:O)/(fK q)|) (j0 _) else 0
lemma Qo{X H q a c:Z}(u:a<=H)(v:c<q) (x:e2 (c+a) q):
 |(∑m∈dY X q c,Zg (m+a))-(X:O)/(fK q)|<=(gQ X H q:O):=by
 let y:(a,c)∈(dI (H+1))×ˢ (dI q):=by simp;omega
 let h:=bs (f:=λac:Z×Z=>if e2 (ac.2+ac.1) q then
   e1 (|(∑m∈dY X q ac.2,Zg (m+ac.1)) -(X:O)/(fK q)|) (j0 _) else 0) y
 let z:=dy.mpr h;simpa[fH,fI,kY x,dz,gQ] using z
lemma oT{u:Type*}[Y u]{d b:u->Z}{a c:Z}(z:c<bD d) (yD:∀i,d i∣c+b i):jY d b a↔e2 (c+a) (bD d):=by
 constructor
 ·rintro⟨y,v,WI,WJ⟩
  let x:=(k7 d b yD y).mp WI;change y % bD d=c % bD d at x;rw[B2 v,B2 z] at x;simpa[x] using WJ
 ·intro w
  exact⟨c,z,yD,w⟩
lemma uW{x:Type*}[Y x]{d b:x->Z}{a:Z}(h:jY d b a):jL d b:=by
 obtain⟨c,y,z,_⟩:=h;exact⟨c,y,z⟩
lemma JI{v:Type*}[Y v]{X H a:Z}{d b:v->Z}(u:∀i,0<d i) (g:bD d<=X)(j:a<=H):
 |(∑m∈j6 X d b,Zg (m+a))-(X:O)*f9 d b a|<=(gQ X H (bD d):O):=by
 by_cases h:jL d b
 ·obtain⟨c,z,yD⟩:=h
  by_cases y:e2 (c+a) (bD d)
  ·rw[q7 X d b z yD,f9,kY ((oT z yD).mpr y)]
   simpa only[jq] using Qo (X:=X) j z y
  ·have x:¬ jY d b a:=λx=>y ((oT z yD).mp x)
   have r:∑m∈j6 X d b,Zg (m+a)=0:=by
    apply da;intro m t;obtain⟨w,Ur⟩:=d0.mp t;have YB:=(bx.mp w).1
    have e:=DQ (kS u) ((k7 d b yD m).mp Ur) y (by omega)
    simp[Zg,e]
   simp only[r,f9,kX x,qD,uD,Fa];exact e0 _
 ·rw[nU X u h]
  have x:¬ jY d b a:=λx=>h (uW x);simp only[N.sum_empty,f9,kX x,qD,uD,Fa];exact e0 _
def Bn{x:Type*}[Y x](d b:x->Z)(a:Z):Prop:=qE d b/\∀p,ZA p->p∣bD d->∀i,p∣d i->¬ QR p (b i) a
lemma pW{j:Type*}[Y j]{d b:j->Z}{a:Z}(g:∀i,Zr (d i)):jY d b a↔Bn d b a:=by
 constructor
 ·intro h
  refine⟨oB (uW h),?_⟩;obtain⟨c,_,yD,w⟩:=h;intro p z x i y e;let v:QR p (c+b i) 0:=Au.mpr (y.trans (yD i))
  let u:p∣c+a:=Au.mp ((e.add_left c).symm.trans v);exact(Nat.not_coprime_of_dvd_of_dvd z.one_lt u x) w
 ·rintro⟨t,WK⟩
  obtain⟨c,r,yD⟩:=oC g t;refine⟨c,r,yD,?_⟩;by_contra w;obtain⟨p,z,Xn,x⟩:=ZA.not_coprime_iff_dvd.mp w
  obtain⟨i,_,y⟩:=(z.prime.dvd_finsetProd_iff d).mp (x.trans (q6 d))
  apply WK p z x i y;let v:QR p (c+b i) 0:=Au.mpr (y.trans (yD i));let u:QR p (c+a) 0:=Au.mpr Xn;exact VL (Ud c) (v.trans u.symm)
lemma Iw{x:Type*}[Y x](X a:Z)(s:N (x->Z))(A:(x->Z)->O)(b:x->Z):(∑m∈bk X (2*X),(∑d∈s,if ∀i,d i∣m+b i then A d else 0)*Zg (m+a))=∑d∈s,A d*∑m∈j6 X d b,Zg (m+a):=by
 simp[dh,WP,uL];rw[dT];apply dU rfl;intro d _;rw[<- dc,<-dE];rfl
lemma BW{x:Type*}[Y x]{X H a:Z}(w:0<X)(j:a<=H) (s:N (x->Z))(A:(x->Z)->O)(b:x->Z) (u:∀d∈s,(∀i,0<d i)/\bD d<=X):
 |Zk X (λm=>(∑d∈s,if ∀i,d i∣m+b i then A d else 0)*Zg (m+a))-∑d∈s,A d*f9 d b a|<=(X:O)⁻¹*∑d∈s,|A d| * (gQ X H (bD d):O):=by
 let y:(0:O)<X:=mod_cast w
 let v:Zk X (λm=>(∑d∈s,if ∀i,d i∣m+b i then A d else 0)*Zg (m+a))-∑d∈s,A d*f9 d b a =(X:O)⁻¹*∑d∈s,A d*((∑m∈j6 X d b,Zg (m+a)) -(X:O)*f9 d b a):=by
  unfold Zk;rw[Iw];let T:(x->Z)->O:=λd=>∑m∈j6 X d b,Zg (m+a)
  change(∑d∈s,A d*T d)/X-(∑d∈s,A d*f9 d b a) =(X:O)⁻¹*∑d∈s,A d*(T d-(X:O)*f9 d b a)
  rw[dZ,dE,<-dk];apply dU rfl;intro d _;field_simp[y.ne']
 rw[v,ho,jH (kc.mpr y)];apply kw _ (Kn.mpr y.le);apply(bl _ _).trans;apply df;intro d z;rw[ho]
 exact kw (JI (u d z).1 (u d z).2 j) (j0 _)
lemma yI(n x:Z)(s:N (o n->Z)) (E:Z->O)(g:∀q,0<=E q) (KQ:∀d∈s,∀i,d i∈bi 1 x) (w:∀d∈s,∀i,Zr (d i)) (c:∀d∈s,bD d<=x):(∑d∈s,E (bD d))<= ∑q∈bi 1 x,if Zr q then
   (((2^n)^(fN q).card:Z):O)*E q else 0:=by
 have j:∀d∈s,bD d∈bi 1 x:=by
  intro d y
  exact bu.mpr ⟨kS (λi=>(bu.mp (KQ d y i)).1),c d y⟩
 rw[<-VH j]
 apply df;intro q YC;let T:=s.filter λd=>bD d=q;have b:T⊆nP n x q:=by intro d y;obtain⟨z,v⟩:=d0.mp y;simp only[nP,d0,Qf];exact⟨KQ d z,w d z,v⟩
 have r:(∑d∈T,E (bD d))=(T.card:O)*E q:=by
  calc
   _=∑_d∈T,E q:=dU rfl λd y=>by rw[(d0.mp y).2]
   _=_:=by simp
 change(∑d∈T,E (bD d))<=_;rw[r];by_cases u:Zr q
 ·rw[kY u]
  have e:=(bn b).trans (yF n x q u);exact kx (by exact_mod_cast e) (g q)
 ·rw[kX u]
  have t:T = ∅:=by apply VC.mpr;intro d y;obtain⟨z,v⟩:=d0.mp y;exact u (v ▸ qo (w d z))
  simp[t]
def qu(n x:Z):N (o n->Z):=(g4 n x).filter λd=>∀i,Zr (d i)
lemma sO{n X:Z}(z:2<=X){F:(o n->O)->O}{Z9:O}(cD:eo F Z9) (m:Z)(v:0< m)(b:o n->Z):aO X F m b=∑d∈qu n ⌊eY (Z9*P (X:O))⌋₊,if ∀i,d i∣m+b i then aV X F d else 0:=by
 rw[qQ z cD m v b];symm;apply dl (bq _ _);intro d u x;let w:aV X F d=0:=by by_contra y;exact x (d0.mpr ⟨u,(gY.mp y).1⟩)
 simp[w,ite_self]
def lU{n:Z}(X:Z) (F:(o n->O)->O)(Z9:O)(b:o n->Z)(a:Z):O:=∑d∈qu n ⌊eY (Z9*P (X:O))⌋₊,aV X F d*f9 d b a
lemma QW{X:Z}(y:2<=X){Z9:O}(qG:Z9<=1):⌊eY (Z9*P (X:O))⌋₊<=X:=by
 let x:(0:O)<X:=mod_cast(by omega:0<X)
 apply pK
 calc
  eY (Z9*P (X:O))<=eY (P (X:O)):=by apply ed.mpr;nlinarith[b9 y]
  _=_:=ee x
lemma LY{n X H a:Z}(u:2<=X)(l:a<=H){F:(o n->O)->O}{Z9 M:O}(qG:Z9<=1) (cD:eo F Z9)(g:0<=M) (c:∀v,(∀i,0<=v i)->|F v|<=M)(b:o n->Z):
 |Zk X (λm=>aO X F m b*Zg (m+a)) -lU X F Z9 b a|<=M/(X:O)*∑q∈bi 1 ⌊eY (Z9*P (X:O))⌋₊,if Zr q then (((2^n)^(fN q).card:Z):O) *(gQ X H q:O) else 0:=by
 let y:Z:=⌊eY (Z9*P (X:O))⌋₊;let s:=qu n y;let KQ:∀d∈s,∀i,d i∈bi 1 y:=by intro d x i;exact Qf.mp (d0.mp (d0.mp x).1).1 i
 let z:∀d∈s,∀i,0<d i:=λd x i=>(bu.mp (KQ d x i)).1
 let e:∀d∈s,∀i,Zr (d i):=λd x=>(d0.mp x).2;let w:∀d∈s,bD d<=y:=by intro d x;exact(O1 (z d x)).trans (d0.mp (d0.mp x).1).2
 let R:∀d∈s,(∀i,0<d i)/\bD d<=X:=λd x=>⟨z d x,(w d x).trans (QW u qG)⟩
 let Q:=BW (by omega:0<X) l s (aV X F) b R
 let r:Zk X (λm=>aO X F m b*Zg (m+a)) =Zk X (λm=>(∑d∈s,if ∀i,d i∣m+b i then
   aV X F d else 0)*Zg (m+a)):=by
  unfold Zk;congr 1;apply dU rfl;intro m S;dsimp only;rw[sO u cD m (by have:=(bx.mp S).1;omega) b]
 rw[r]
 let t:|Zk X (λm=>(∑d∈s,if ∀i,d i∣m+b i then
  aV X F d else 0)*Zg (m+a))-lU X F Z9 b a|<=(X:O)⁻¹*∑d∈s,|aV X F d| *(gQ X H (bD d):O):=by
  convert Q using 1;congr 2;unfold Zk;congr 1;apply dU rfl;intro m _;dsimp only;congr 1;apply dU rfl;intro d _
  split_ifs <;> rfl
 apply t.trans
 let j:∑d∈s,|aV X F d| *(gQ X H (bD d):O)<=M*∑d∈s,(gQ X H (bD d):O):=by
  rw[dE];apply df;intro d x
  exact kx ((uO X F d).trans (c _ (kP u (z d x)))) (e0 _)
 let V8:=yI n y s (λq=>(gQ X H q:O)) (λq=>e0 _) KQ e w
 calc
  (X:O)⁻¹*∑d∈s,|aV X F d| *(gQ X H (bD d):O)<=(X:O)⁻¹*(M*∑d∈s,(gQ X H (bD d):O)):=kw j (by positivity)
  _<=(X:O)⁻¹*(M*∑q∈bi 1 y,if Zr q then
   (((2^n)^(fN q).card:Z):O)*(gQ X H q:O) else 0):=kw (kw V8 g) (by positivity)
  _=_:=by ring
end
section
def qB{j:Z}(t:o j->O):O:=∑i,t i
def Yy(lambda:O)(j:Z):O:=lambda^j/(fL j)
def f8{j:Z}(f:(o (j+1)->O)->O) (t:o j->O):O:=∫u:O,f (w3 t u)
def fG{j:Z}(f:(o j->O)->O):O:=∫t,f t^2
def lZ(lambda:O)(k:Z) (f:(j:Z)->(o j->O)->O):O:=∑j∈dI (k+1),Yy lambda j*fG (f j)
def Oc(lambda:O)(k:Z) (f:(j:Z)->(o j->O)->O):O:=lambda*∑j∈dI (k+1),Yy lambda j *fG (λt=>f j t+f8 (f (j+1)) t)
@[simp] lemma Wz (j:Z):fG (0:(o j->O)->O)=0:=by simp[fG]
@[simp] lemma Ue (j:Z):f8 (0:(o (j+1)->O)->O)=0:=by
 funext t;simp[f8]
def g3{j:Z}(f:(o j->O)->O):Prop:=∀(e:ue (o j)) (t:o j->O),f (t ∘ e)=f t
def aP(j:Z)(x:O):hW (o j->O):={t | (∀i,0<t i)/\qB t<x}
lemma vX{j:Z}{f:(o (j+1)->O)->O} (y:ŀ f⊆{t | ∀i,0<t i})(t:o j->O):f8 f t=∫u in Ici (0:O),f (w3 t u):=by
 unfold f8;rw[<-zM HG];apply du
 filter_upwards[] with u
 by_cases x:u∈Ici (0:O)
 ·rw[Av x]
 ·rw[At x]
  by_contra z;apply x;change 0<=u;simpa[wR] using(y z (wF j)).le
def dN(x:O)(k:Z)(f:(j:Z)->(o j->O)->O):Prop:=0<k/\(∀j,j<=k->G O ∞ (f j)/\Zc (f j)/\uI (f j)⊆aP j x/\g3 (f j))/\(∀j,k<j->f j=0)
def gT(k n:Z):Z:=(b8^k) n
lemma LZ(k:Z):gT k 1=1:=by exact(Vz.pow).1
lemma vY(k n:Z):gT (k+1) n=∑d∈(fM n),gT k d:=by
 simp only[gT,qy,b4]
lemma JK(k:Z){p:Z}(x:ZA p):gT k p=k:=by
 induction k with
 | zero=>simp[gT,x.ne_one]
 | succ k ih=>
  rw[vY,x.divisors];simp[x.ne_one.symm,LZ,ih,Nat.add_comm]
lemma Cw(k:Z){q:Z}(y:Zr q):gT k q=k^(fN q).card:=by
 rw[gT,<-Ty (Vz.pow) y]
 calc
  _=∏p∈(fN q),k:=zk rfl λp x=>JK k (EJ x)
  _=_:=by simp
lemma JL(f:Z->O)(R:∀n,0<=f n)(Q:Z):(∑q∈bi 1 Q,(∑d∈(fM q),f d)/(q:O))<=(∑d∈bi 1 Q,f d/(d:O))*(kI Q:O):=by
 let s:=(bi 1 Q).sigma λq=>(fM q);let t:=(bi 1 Q)×ˢ (bi 1 Q);let e:(a:Z)×Z->Z×Z:=λx=>(x.2,x.1/x.2)
 have V9:∀x∈s,e x∈t:=by
  rintro⟨q,d⟩ j;obtain⟨w,z⟩:=dB.mp j;obtain⟨c,Vm⟩:=bu.mp w;obtain⟨y,H⟩:=eR.mp z;have r:0<d:=Nat.pos_of_dvd_of_pos y c
  have Wa:d<=q:=eP c y;have VO:0<q/d:=Nat.div_pos Wa r;exact d8.mpr ⟨bu.mpr ⟨r,Wa.trans Vm⟩,bu.mpr ⟨VO,(eI q d).trans Vm⟩⟩
 have Wb:h6 e s:=by
  rintro⟨q,d⟩ j ⟨v,u⟩ A g;obtain⟨w,z⟩:=dB.mp j;obtain⟨B,b⟩:=dB.mp A
  have i:d=u:=jk fH g;have l:q/d=v/u:=jk fI g;have y:d∣q:=(eR.mp z).1;have Xo:u∣v:=(eR.mp b).1;have F:q=v:=by rw[<- eJ y,<- eJ Xo,l,i]
  subst u;subst v;rfl
 have S:(∑q∈bi 1 Q,(∑d∈(fM q),f d)/(q:O))=∑x∈s,f (e x).1/(e x).1/(e x).2:=by
  dsimp only[s]
  rw[N.sum_sigma];apply dU rfl;intro q w;rw[dZ];apply dU rfl;intro d z;have y:=(eR.mp z).1;dsimp only[e];rw[div_div,<-eB,Nat.mul_div_cancel' y]
 rw[S]
 calc
  _=∑x∈s.image e,f x.1/(x.1:O)/(x.2:O):=by rw[dd Wb]
  _<=∑x∈t,f x.1/(x.1:O)/(x.2:O):=dg (N.image_subset_iff.mpr V9) (λx _ _=>k2 (k2 (R _) (eC _)) (eC _))
  _=_:=by
   simp only[t,N.sum_product,jq,dh,dE,kK,eX,eU,eV]
   rw[dT]
lemma vF(k Q:Z):(∑q∈bi 1 Q,(gT k q:O)/(q:O))<=(kI Q:O)^k:=by
 induction k with
 | zero=>
  by_cases y:Q=0
  ·subst Q;simp
  ·let x:1<=Q:=Nat.one_le_iff_ne_zero.mpr y
   simp[gT,b5,ite_div,x]
 | succ k ih=>
  let h:=JL (λn=>(gT k n:O)) (λn=>eC _) Q
  simp[vY,pS] at ⊢;apply h.trans;rw[qy];exact kx ih (by simp[kK,eX,eU,eV];exact dj λ_ _=>Kn.mpr (eC _))
lemma oD(T Q:Z):(∑q∈bi 1 Q,if Zr q then (T:O)^(fN q).card/q else 0)<=(kI Q:O)^T:=by
 apply(df (g:=λq=>(gT T q:O)/(q:O)) ?_).trans (vF T Q)
 intro q _
 split_ifs with x
 ·rw[Cw T x,eG]
 ·positivity
lemma KR{q:Z}(x:Zr q):q<=2^(fN q).card*(fK q):=by
 rw[VD,EF x,İ (eS x.ne_zero),qn]
 calc
  q=∏p∈(fN q),p:=(EF x).symm
  _<=∏p∈(fN q),2*(p-1):=by apply KT;intro p y;have:=(EJ y).two_le;omega
  _=_:=by rw[AT,ET]
lemma FU(K Q:Z)(E:Z->O)(y:∀q,0<=E q){X L:O}(e:0<=X)(t:0<=L) (r:∀q∈bi 1 Q,Zr q->E q<=X/(q:O)*(L+2^(fN q).card)):(∑q∈bi 1 Q,if Zr q then (K:O)^(fN q).card*E q else 0)^2<=
  (∑q∈bi 1 Q,E q)*X *(L*(kI Q:O)^(K^2)+(kI Q:O)^(2*K^2)):=by
 let s:=bi 1 Q;let w:Z->O:=λq=>if Zr q then (K:O)^(fN q).card else 0
 have z:=di s (λq=>h3 (E q)) (λq=>w q*h3 (E q))
 have v:∀q,h3 (E q)*(w q*h3 (E q))=w q*E q:=by
  intro q
  calc
   _=w q*(h3 (E q))^2:=by ring
   _=_:=by rw[h1 (y q)]
 simp only[v,q3,h1 (y _)] at z
 have EH:(∑q∈s,w q^2*E q)<=X*(L*(kI Q:O)^(K^2)+(kI Q:O)^(2*K^2)):=by
  have j:∀q∈s,w q^2*E q<=X*(L*(if Zr q then ((K^2:Z):O)^(fN q).card/q else 0) +(if Zr q then ((2*K^2:Z):O)^(fN q).card/q else 0)):=by
   intro q u;have S8:(0:O)<q:=by exact_mod_cast(bu.mp u).1
   by_cases x:Zr q
   ·simp only[w,kY x]
    calc
     _<=((K:O)^(fN q).card)^2*(X/(q:O)*(L+2^(fN q).card)):=kw (r q u x) (u3 _)
     _=_:=by
      rw[eB,eE,eG,q3,<-Bt,B7,Bt]
      ring
   ·simp[w,x]
  calc
   _<=∑q∈s,X*(L *(if Zr q then ((K^2:Z):O)^(fN q).card/q else 0) +(if Zr q then ((2*K^2:Z):O)^(fN q).card/q else 0)):=df j
   _=X*(L*(∑q∈s,if Zr q then ((K^2:Z):O)^(fN q).card/q else 0)+∑q∈s,if Zr q then ((2*K^2:Z):O)^(fN q).card/q else 0):=by
    simp only[dE,dP,mul_add]
   _<=_:=kw (jJ (kw (oD (K^2) Q) t) (oD (2*K^2) Q)) e
 have WL:0<=∑q∈s,E q:=dj λq _=>y q;have h:=z.trans (kw EH WL);simp only[w,WP,uL] at h;simpa only[ks] using h
lemma KV{X H q a c:Z}(l:1<=X)(y:0<q) (u:q<=X)(i:a<=H)(j:c<q)(v:Zr q):
 |(∑m∈dY X q c,Zg (m+a))-(X:O)/(fK q)|<=(X:O)/(q:O)*(3*P (2*X+H)+2^(fN q).card):=by
 have S8:(0:O)<q:=by exact_mod_cast y
 have Xp:(0:O)<(fK q):=by exact_mod_cast eT.mpr y
 have b:(1:O)<=(X:O)/q:=(kh S8).mpr (by simpa using(show(q:O)<=X by exact_mod_cast u));have UG:(1:O)<=2*X+H:=by exact_mod_cast(show 1<=2*X+H by omega)
 have z:0<=P (2*X+H):=ej UG
 have Wd:∀m∈dY X q c,Zg (m+a)<=P (2*X+H):=by
  intro m t;have Uj:=(bx.mp (d0.mp t).1).2;by_cases x:ZA (m+a)
  ·rw[Zg,kY x]
   exact eh (by exact_mod_cast x.pos) (by exact_mod_cast(show m+a<=2*X+H by omega))
  ·simpa[Zg,x]
 have w:(∑m∈dY X q c,Zg (m+a))<=3*((X:O)/q)*P (2*X+H):=by
  calc
   _<=∑m∈dY X q c,P (2*X+H):=df Wd
   _=((dY X q c).card:O)*P (2*X+H):=by simp
   _<=((X:O)/q+2)*P (2*X+H):=by apply kx _ z;have Q:=(hm.mp (vV X y j)).2;linarith
   _<=_:=kx (by linarith) z
 have Xq:(X:O)/(fK q)<=(X:O)/q*(2:O)^(fN q).card:=by
  have e:(q:O)<=(2:O)^(fN q).card*(fK q):=by exact_mod_cast KR v
  apply(jx Xp).mpr;have r:=kw e (show 0<=(X:O)/q by positivity);field_simp at r ⊢;nlinarith
 calc
  _<=(∑m∈dY X q c,Zg (m+a))+(X:O)/(fK q):=by
   have d:0<=∑m∈dY X q c,Zg (m+a):=dj λm _=>Ey (m+a);have g:0<=(X:O)/(fK q):=by positivity
   exact Nn.mpr ⟨by linarith,by linarith⟩
  _<=3*((X:O)/q)*P (2*X+H)+(X:O)/q*2^(fN q).card:=jJ w Xq
  _=_:=by ring
lemma Qr{X H q:Z}(v:1<=X)(t:0<q) (z:q<=X)(u:Zr q):(gQ X H q:O)<=(X:O)/(q:O)*(3*P (2*X+H)+2^(fN q).card):=by
 let y:0<=(X:O)/(q:O) *(3*P (2*X+H)+2^(fN q).card):=by
  have:0<=P (2*X+H):=ej (mod_cast(show 1<=2*X+H by omega))
  positivity
 change gQ X H q<=e1 _ y;apply dm;rintro⟨a,c⟩ x;let w:a<=H:=by simpa using(d8.mp x).1
 let j:c<q:=dA.mp (d8.mp x).2;dsimp only
 split_ifs
 ·exact KV v t z w j u
 ·exact zero_le
def eO(f:Z->O)(L U q c:Z):O:=∑n∈(bk L U).filter (λn=>n % q=c),f n
def kG(f:Z->O)(x q c:Z):O:=eO f 0 x q c
lemma nV(f:Z->O){L U:Z}(v:L<=U)(q c:Z):kG f U q c-kG f L q c=eO f L U q c:=by
 have x:bk 0 U=bk 0 L ∪ bk L U:=by ext n;simp only[bx,N.mem_union];omega
 have y:Disjoint ((bk 0 L).filter λn=>n % q=c)
  ((bk L U).filter λn=>n % q=c):=by
  apply bp.mpr;intro n u z;have w:=(bx.mp (d0.mp u).1).2;have j:=(bx.mp (d0.mp z).1).1;omega
 simp only[kG,eO,x,N.filter_union,N.sum_union y];ring
lemma F3(f:Z->O)(X q a:Z){c:Z}(v:c<q):(∑m∈dY X q c,f (m+a)) =eO f (X+a) (2*X+a) q ((c+a)%q):=by
 apply N.sum_bij (λm _=>m+a)
 ·intro m y
  obtain⟨y,w⟩:=d0.mp y;obtain⟨U7,Uj⟩:=bx.mp y;apply d0.mpr;refine⟨bx.mpr ⟨by omega,by omega⟩,?_⟩;let x:QR q m c:=by change m % q=c % q;rw[w,B2 v]
  exact x.add_right a
 ·intro m _ n _ e
  omega
 ·intro n z
  obtain⟨z,t⟩:=d0.mp z;obtain⟨YH,YI⟩:=bx.mp z;let u:a<=n:=by omega
  refine⟨n-a,d0.mpr ⟨bx.mpr ⟨by omega,by omega⟩,?_⟩,zs u⟩;let x:QR q ((n-a)+a) (c+a):=by change((n-a)+a) % q=(c+a) % q;simpa[zs u] using t
  let j:=ľ a x;simpa[QR,B2 v] using j
 ·intro m _
  rfl
lemma Cz(n:Z):Zg n<=b6 n:=by
 by_cases x:ZA n
 ·simp[Zg,x,KC x]
 ·simp[Zg,x]
lemma JM(x:Z):(∑n∈bk 0 x,(b6 n-Zg n)) =Chebyshev.psi x-Chebyshev.theta x:=by
 simp[dk,Chebyshev.psi,Chebyshev.theta,eM,Zg,dc]
lemma Ek(f:Z->O)(x:∀n,0<=f n)(L U q c:Z):0<=eO f L U q c:=dj λn _=>x n
lemma DU{U:Z}(z:1<=U)(L q c:Z):
 |eO b6 L U q c-eO Zg L U q c|<=2*h3 U*P U:=by
 let y:0<=eO b6 L U q c -eO Zg L U q c:=by
  rw[eO,eO,<-dk];exact dj λn _=>uC.mpr (Cz n)
 rw[j1 y,eO,eO,<-dk]
 calc
  _<=∑n∈bk 0 U,(b6 n-Zg n):=by
   apply dg
   ·intro n x
    obtain⟨x,_⟩:=d0.mp x;obtain⟨YU,Wf⟩:=bx.mp x;exact bx.mpr ⟨by omega,Wf⟩
   ·intro n _ _
    exact uC.mpr (Cz n)
  _=Chebyshev.psi U-Chebyshev.theta U:=JM U
  _<=_:=Chebyshev.psi_sub_theta_le (mod_cast z)
lemma Bp{L U bound:Z}(z:U<=bound)(u:1<=bound)(q c:Z):eO Zg L U q c<=(U-L:Z)*P bound:=by
 let y:0<=P (bound:O):=ej (mod_cast u)
 calc
  _<=∑n∈(bk L U).filter (λn=>n % q=c),P bound:=by
   apply df;intro n v;let Wf:=(bx.mp (d0.mp v).1).2;by_cases x:ZA n
   ·rw[Zg,kY x]
    exact eh (mod_cast x.pos) (mod_cast Wf.trans z)
   ·simpa[Zg,x]
  _=(((bk L U).filter (λn=>n % q=c)).card:O)*P bound:=by simp
  _<=(U-L:Z)*P bound:=by
   apply kx _ y
   exact_mod_cast(bm (bk L U) (λn=>n % q=c)).trans_eq (ı L U)
lemma CJ{X H a:Z}(e:1<=X)(w:a<=H)(q c:Z):
 |eO Zg (X+a) (2*X+a) q c-eO Zg X (2*X) q c|<=2*(H:O)*P (2*X+H):=by
 let x:eO Zg (X+a) (2*X+a) q c-eO Zg X (2*X) q c =eO Zg (2*X) (2*X+a) q c-eO Zg X (X+a) q c:=by
  rw[<-nV Zg (by omega),<-nV Zg (by omega),<-nV Zg (by omega),<-nV Zg (by omega)]
  ring
 rw[x]
 let u:=Bp (L:=2*X) (U:=2*X+a) (bound:=2*X+H) (by omega) (by omega) q c
 let v:=Bp (L:=X) (U:=X+a) (bound:=2*X+H) (by omega) (by omega) q c
 simp[TF,Ax,eB,eE] at u v;let j:=Ek Zg Ey (2*X) (2*X+a) q c;let t:=Ek Zg Ey X (X+a) q c;let y:(a:O)<=H:=mod_cast w
 let z:0<=P (2*(X:O)+H):=ej (mod_cast(show 1<=2*X+H by omega))
 let YV:=kx y z;exact Nn.mpr ⟨by linarith,by linarith⟩
def gW(x:O)(q:Z):NNReal:=(dI q).sup λc=>if e2 c q then
  e1 (|kG b6 ⌊x⌋₊ q c-x/(fK q)|) (j0 _) else 0
lemma Bq(X:Z){q c:Z}(y:c<q)(x:e2 c q):
 |kG b6 X q c-(X:O)/(fK q)|<=(gW X q:O):=by
 let h:=bs (f:=λc=>if e2 c q then
  e1 (|kG b6 ⌊(X:O)⌋₊ q c -(X:O)/(fK q)|) (j0 _) else 0) (dA.mpr y)
 let z:=dy.mpr h;simpa[kY x,dz,eM,gW] using z
def dQ:Prop:=∀A:O,0<A->∃b:O,0<b/\∃M:O,0<M/\∃x₀:O,1<x₀/\∀x:O,x₀<=x->(∑q∈bi 1 ⌊x^(1/2:O)*(P x)^(-b)⌋₊,(gW x q:O))<=M*x*(P x)^(-A)
lemma s7(X:Z){q c:Z} (z:c<q)(y:e2 c q):
 |eO b6 X (2*X) q c-(X:O)/(fK q)|<=(gW (2*X:Z) q:O)+(gW X q:O):=by
 rw[<-nV _ (by omega)]
 let x:kG b6 (2*X) q c -kG b6 X q c-(X:O)/(fK q) =(kG b6 (2*X) q c-((2*X:Z):O)/(fK q)) -(kG b6 X q c-(X:O)/(fK q)):=by
  push_cast;ring
 rw[x]
 exact(abs_sub _ _).trans (jJ (Bq (2*X) z y) (Bq X z y))
lemma yJ{X H q a c:Z}(z:1<=X) (u:a<=H)(v:c<q)(y:e2 (c+a) q):
 |(∑m∈dY X q c,Zg (m+a))-(X:O)/(fK q)|<=(gW (2*X:Z) q:O)+(gW X q:O) +2*h3 (2*(X:O))*P (2*(X:O)) +2*(H:O)*P (2*X+H):=by
 let r:=(c+a)%q;let w:0<q:=by omega
 let j:r<q:=Ba _ w;let WM:e2 r q:=by change Nat.gcd ((c+a)%q) q=1;rw[<-Nat.gcd_rec q (c+a),Nat.gcd_comm];exact y
 rw[F3 Zg X q a v];let d:=CJ z u q r;let x:=DU (U:=2*X) (by omega) X q r;let e:=s7 X j WM
 let t:=Uw (eO Zg (X+a) (2*X+a) q r) (eO Zg X (2*X) q r) ((X:O)/(fK q))
 let Vq:=Uw (eO Zg X (2*X) q r) (eO b6 X (2*X) q r) ((X:O)/(fK q))
 rw[abs_sub_comm (eO b6 _ _ _ _)] at x;norm_cast at x
 simpa[r] using(show |eO Zg (X+a) (2*X+a) q r-(X:O)/(fK q)|<=(gW (2*X:Z) q:O)+(gW X q:O) +2*h3 (2*(X:O))*P (2*(X:O)) +2*(H:O)*P (2*X+H) by
  push_cast at x;linarith)
lemma DX{X H q:Z}(u:1<=X):(gQ X H q:O)<=(gW (2*X:Z) q:O)+(gW X q:O) +2*h3 (2*(X:O))*P (2*(X:O)) +2*(H:O)*P (2*X+H):=by
 let j:0<=P (2*(X:O)):=ej (mod_cast(show 1<=2*X by omega))
 let Yo:0<=P (2*(X:O)+H):=ej (mod_cast(show 1<=2*X+H by omega))
 let y:0<=(gW (2*X:Z) q:O)+(gW X q:O) +2*h3 (2*(X:O))*P (2*(X:O)) +2*(H:O)*P (2*X+H):=by positivity
 change gQ X H q<=e1 _ y;apply dm;rintro⟨a,c⟩ x;let v:a<=H:=by simpa using(d8.mp x).1
 let w:c<q:=dA.mp (d8.mp x).2;dsimp only
 split_ifs with z
 ·exact yJ u v w z
 ·exact zero_le
lemma zK{X:Z}(x:1<=X)(H Q:Z):(∑q∈bi 1 Q,(gQ X H q:O))<=(∑q∈bi 1 Q,(gW (2*X:Z) q:O)) +(∑q∈bi 1 Q,(gW X q:O)) +(Q:O)*(2*h3 (2*(X:O))*P (2*(X:O)) +2*(H:O)*P (2*X+H)):=by
 apply(df (λq _=>DX (H:=H) (q:=q) x)).trans_eq;simp[dP,dX,eA,e3,qj]
 ring
def jf(Z9:O)(X:Z):Z:=⌊(X:O)^Z9⌋₊
lemma F5{Z9:O}(i7:Z9<1/2)(b:O):∀ᶠ x:O in bg,x^Z9<=x^(1/2:O)*(P x)^(-b):=by
 have h:=(Fz b (show(0:O)<1/2-Z9 by linarith)).bound (show(0:O)<1 by norm_num)
 filter_upwards[h,zB 1] with x u v
 have y:0<x:=by linarith
 have z:0<P x:=ek v;simp only[en,j1 (ev z.le _),j1 (ev y.le _),qn] at u
 rw[eu z.le,<-jq];apply(kh (ez z b)).mpr
 calc
  _<=x^Z9*x^(1/2-Z9):=kw u (ev y.le _)
  _=_:=by rw[<-ep y];congr 1;ring
lemma JN(x:O)(Q:Z):0<=∑q∈bi 1 Q,(gW x q:O):=by positivity
lemma zL(k6:dQ){Z9:O} (i7:0<=Z9)(jZ:Z9<1/2){k:Z}(t:1<=k)(A:Z):bf (λX:Z=>((∑q∈bi 1 (jf Z9 X),(gW (k*X:Z) q:O))/X) *(P (X:O))^A) bg (qF 0):=by
 obtain⟨b,d,M,c,x₀,r,u⟩:=k6 (A+1) (by positivity);let XH:(0:O)<k:=mod_cast(show 0<k by omega)
 let Vr:bf (λX:Z=>(X:O)) bg bg:=uF;let UK:bf (λX:Z=>((k*X:Z):O)) bg bg:=by simpa[eB] using Vr.const_mul_atTop XH
 let Ut:bf (λX:Z=>P (X:O)) bg bg:=h5.comp Vr
 let v:bf (λX:Z=>(M*(k:O))/P (X:O)) bg (qF 0):=by
  simpa[jq,qD,dr] using (Tg.comp Ut).const_mul (M*(k:O))
 apply Eu _ _ v
 ·filter_upwards[bh 2] with X y
  exact kz (k2 (JN _ _) (eC _)) (qt (b9 y).le _)
 ·filter_upwards[bh 2,UK.eventually (bh x₀),UK.eventually (F5 jZ b)] with X y e TJ
  let x:(0:O)<X:=mod_cast(show 0<X by omega)
  let Qg:0<P (X:O):=b9 y;let YJ:(0:O)<((k*X:Z):O):=by positivity
  let Wg:(X:O)<=((k*X:Z):O):=mod_cast(Nat.le_mul_of_pos_left X t)
  let Xr:P (X:O)<=P ((k*X:Z):O):=eh x Wg
  let j:jf Z9 X<= ⌊(((k*X:Z):O))^(1/2:O)*(P ((k*X:Z):O))^(-b)⌋₊:=Nat.floor_le_floor ((O.rpow_le_rpow x.le Wg i7).trans TJ)
  let w:(∑q∈bi 1 (jf Z9 X),(gW (k*X:Z) q:O))<=M*((k*X:Z):O)*(P ((k*X:Z):O))^(-(A+1:O)):=by
   apply kl _ (u _ e);apply dg (N.Icc_subset_Icc kk j);intro q _ _;exact e0 _
  let XC:(P ((k*X:Z):O))^(-(A+1:O))<=(P (X:O))^(-(A+1:O)):=es Qg Xr (by have:=eC (α:=O) A;linarith)
  calc
   _<=(M*((k*X:Z):O)*(P ((k*X:Z):O))^(-(A+1:O))/X) *(P (X:O))^A:=kx (js w x.le) (by positivity)
   _<=(M*((k*X:Z):O)*(P (X:O))^(-(A+1:O))/X) *(P (X:O))^A:=by gcongr
   _=(M*(k:O))/P (X:O):=by
    rw[eu Qg.le];let z:(A:O)+1=((A+1:Z):O):=by push_cast;rfl
    rw[z,et,qy,eB];field_simp
lemma r6(H:Z->Z){x B:O} (v:∀ᶠ X:Z in bg,(H X:O)<=x*(P (X:O))^B):∀ᶠ X:Z in bg,H X<=X:=by
 let z:bf (λX:Z=>x*((P (X:O))^B/(X:O)))
  bg (qF 0):=by
  let y:=((Fz B (show(0:O)<1 by norm_num)).tendsto_div_nhds_zero
   ).comp uF
  simpa[ew,dr,qD] using y.const_mul x
 filter_upwards[v,z.eventually (Fj (show(0:O)<1 by norm_num)),bh 1] with X Uh oA w
 let u:(0:O)<X:=mod_cast(show 0<X by omega)
 let y:x*(P (X:O))^B<=(X:O):=by rw[<-ku] at oA;exact(div_lt_one u).mp oA |>.le
 exact_mod_cast Uh.trans y
lemma CQ{X H:Z}(y:3<=X)(x:H<=X):P (2*(X:O)+H)<=2*P (X:O):=by
 let YZ:(3:O)<=X:=mod_cast y
 let YM:(H:O)<=X:=mod_cast x
 let z:(0:O)<X:=by linarith
 calc
  _<=P ((X:O)^2):=eh (by positivity) (by nlinarith)
  _=_:=by rw[bQe];norm_num
lemma F6{x L:O}(y:0<x)(Z9 b:O):x^Z9*x^b*L/x=L/x^(1-Z9-b):=by
 rw[jq L,<-eu y.le];let z:-(1-Z9-b)=Z9+b-1:=by ring
 rw[z,h0 y,ep y,ew];ring
lemma BZ(H:Z->Z){Z9 x B:O} (jZ:Z9<1/2)(d:0<x) (t:∀ᶠ X:Z in bg,(H X:O)<=x*(P (X:O))^B)(A:Z):bf (λX:Z=>((jf Z9 X:O) *(2*h3 (2*(X:O))*P (2*(X:O)) +2*(H X:O)*P (2*(X:O)+H X))/X) *(P (X:O))^A) bg (qF 0):=by
 have WO:bf (λX:Z=>(P (X:O))^((A:O)+1)/(X:O)^(1/2-Z9)) bg (qF 0):=by
  exact((Fz ((A:O)+1) (by linarith)).tendsto_div_nhds_zero
   ).comp uF
 have WQ:bf (λX:Z=>(P (X:O))^(B+(A:O)+1)/(X:O)^(1-Z9)) bg (qF 0):=by
  exact((Fz (B+(A:O)+1) (by linarith)).tendsto_div_nhds_zero
   ).comp uF
 have v:=(WO.const_mul 8).add (WQ.const_mul (4*x));simp only[qD,ji] at v;apply Eu _ _ v
 ·filter_upwards[bh 3] with X u
  have Vt:0<=P (2*(X:O)):=ej (by exact_mod_cast(show 1<=2*X by omega))
  have Vv:0<=P (2*(X:O)+H X):=ej (by exact_mod_cast(show 1<=2*X+H X by omega))
  have c:0<=P (X:O):=(b9 (by omega)).le;positivity
 ·filter_upwards[t,r6 H t,bh 3] with X Uh Xt u
  have y:(0:O)<X:=by exact_mod_cast(show 0<X by omega)
  have z:0<P (X:O):=b9 (by omega);have Vt:P (2*(X:O))<=2*P (X:O):=by simpa only[eH,ji] using CQ (H:=0) u (pd X)
  have Vv:=CQ u Xt;have XL:0<=P (2*(X:O)):=ej (by exact_mod_cast(show 1<=2*X by omega))
  have XM:0<=P (2*(X:O)+H X):=ej (by exact_mod_cast(show 1<=2*X+H X by omega))
  have r:h3 (2*(X:O))<=2*(X:O)^(1/2:O):=by rw[<- h4];apply(O.sqrt_le_left (by positivity)).mpr;nlinarith[h1 y.le]
  have g:(jf Z9 X:O)<=(X:O)^Z9:=eL (ev y.le _)
  calc
   _<=((X:O)^Z9 *(2*(2*(X:O)^(1/2:O))*(2*P (X:O)) +2*(x*(P (X:O))^B)*(2*P (X:O)))/X) *(P (X:O))^A:=by gcongr
   _=8*((P (X:O))^((A:O)+1)/(X:O)^(1/2-Z9)) +(4*x)*((P (X:O))^(B+(A:O)+1)/(X:O)^(1-Z9)):=by
    have XO:(P (X:O))^((A:O)+1)=(P (X:O))^A*P (X:O):=by rw[ep z,et,ew]
    have Xv:(P (X:O))^(B+(A:O)+1) =(P (X:O))^B*(P (X:O))^A*P (X:O):=by
     rw[ep z,ep z,et,ew]
    rw[XO,Xv]
    have w:=F6 (L:=P (X:O)) y Z9 (1/2);have j:=F6 (L:=P (X:O)) y Z9 0;simp only[O.rpow_zero,q0,uD] at j;have e:(1:O)-Z9-1/2=1/2-Z9:=by ring
    rw[e] at w
    calc
     _=8*(P (X:O))^A *((X:O)^Z9*(X:O)^(1/2:O)*P (X:O)/(X:O)) +(4*x)*(P (X:O))^B*(P (X:O))^A *((X:O)^Z9*P (X:O)/(X:O)):=by ring
     _=_:=by rw[w,j];ring
lemma Iz(k6:dQ)(H:Z->Z){Z9 x B:O}(i7:0<=Z9)(jZ:Z9<1/2)(j:0<x) (t:∀ᶠ X:Z in bg,(H X:O)<=x*(P (X:O))^B)(A:Z):bf (λX:Z=>((∑q∈bi 1 (jf Z9 X),(gQ X (H X) q:O))/X) *(P (X:O))^A) bg (qF 0):=by
 have v:=zL k6 i7 jZ (k:=1) (by norm_num) A
 have w:=zL k6 i7 jZ (k:=2) (by norm_num) A;have u:=BZ H jZ j t A;have z:=(w.add v).add u;simp only[ji,qn] at z;apply Eu _ _ z
 ·filter_upwards[bh 2] with X y
  have r:=(b9 y).le;positivity
 ·filter_upwards[bh 2] with X y
  have e:=kx (js (zK (X:=X) (by omega) (H X) (jf Z9 X)) (show(0:O)<=X by positivity)) (qt (b9 y).le A)
  convert e using 1 <;> try with_reducible_and_instances rfl
  ring
lemma sP(Q:Z):0<=(kI Q:O):=by simp[kI,eX,eU,eV];positivity
lemma Od{Q X:Z}(XP:Q<=X)(y:1<=P (X:O)):(kI Q:O)<=2*P (X:O):=by
 let x:(kI Q:O)<=(kI X:O):=by simp[kI,eX,eU,eV];exact dg (dJ XP) (by intros;positivity)
 let z:=kU X;linarith
lemma Sb{Z9:O}(i7:Z9<=1){X:Z}(u:1<=X):jf Z9 X<=X:=by
 let z:(1:O)<=X:=mod_cast u
 let x:=O.rpow_le_rpow_of_exponent_le z i7;rw[ew] at x;let y:=eL (ev (eC X) Z9);exact_mod_cast y.trans x
lemma IG(K:Z){X H Q:Z} (v:3<=X)(z:H<=X)(u:Q<=X)(x:1<=P (X:O)):3*P (2*(X:O)+H)*(kI Q:O)^(K^2) +(kI Q:O)^(2*K^2)<=(6*(2:O)^(K^2)+(2:O)^(2*K^2))*(P (X:O))^(2*K^2+1):=by
 let w:0<=P (X:O):=by linarith
 let Wh:=Od u x;let j:=CQ v z;let WR:(P (X:O))^(K^2+1)<=(P (X:O))^(2*K^2+1):=qr x (by omega)
 let y:(P (X:O))^(2*K^2)<=(P (X:O))^(2*K^2+1):=qr x (by omega)
 calc
  _<=(3*(2*P (X:O)))*(2*P (X:O))^(K^2) +(2*P (X:O))^(2*K^2):=by
   apply jJ
   ·apply kv
    ·linarith
    ·exact qq (sP Q) Wh _
    ·exact qt (sP Q) _
    ·positivity
   ·exact qq (sP Q) Wh _
  _=6*(2:O)^(K^2)*(P (X:O))^(K^2+1) +(2:O)^(2*K^2)*(P (X:O))^(2*K^2):=by rw[q3,q3,qy];ring
  _<=_:=by nlinarith[kw WR (show(0:O)<=6*2^(K^2) by positivity),mul_le_mul_of_nonneg_left y (show(0:O)<=2^(2*K^2) by positivity)]
def kV(K X H Q:Z):O:=∑q∈bi 1 Q,if Zr q then (K:O)^(fN q).card *(gQ X H q:O) else 0
lemma w7(K X H Q:Z):0<=kV K X H Q:=by
 apply dj;intro q _
 split_ifs <;> positivity
lemma JO(K:Z){X H Q:Z} (j:3<=X)(v:H<=X)(x:Q<=X)(w:1<=P (X:O)):(kV K X H Q)^2<=(∑q∈bi 1 Q,(gQ X H q:O))*X *((6*(2:O)^(K^2)+(2:O)^(2*K^2))*(P (X:O))^(2*K^2+1)):=by
 let u:0<=3*P (2*(X:O)+H):=by
  let e:0<=P (2*(X:O)+H):=ej (mod_cast(show 1<=2*X+H by omega))
  positivity
 apply(FU K Q (λq=>(gQ X H q:O)) (λq=>e0 _) (eC X) u ?_).trans
 ·apply kw (IG K j v x w)
  positivity
 ·intro q t z
  obtain⟨y,Vm⟩:=bu.mp t;exact Qr (by omega) y (Vm.trans x) z
lemma IL(k6:dQ)(K:Z)(H:Z->Z){Z9 x B:O}(i7:0<=Z9)(jZ:Z9<1/2)(e:0<x) (v:∀ᶠ X:Z in bg,(H X:O)<=x*(P (X:O))^B)(A:Z):bf (λX:Z=>(kV K X (H X) (jf Z9 X)/X) *(P (X:O))^A) bg (qF 0):=by
 let c:O:=6*(2:O)^(K^2)+(2:O)^(2*K^2);let b:0<=c:=by dsimp[c];positivity
 let u:=(Iz k6 H i7 jZ e v (2*K^2+1+2*A)).const_mul c
 simp[qD] at u;let z:=u.sqrt;simp[O.sqrt_zero] at z;let Ut:bf (λX:Z=>P (X:O)) bg bg:=h5.comp uF
 apply Eu _ _ z
 ·filter_upwards[bh 2] with X y
  exact kz (k2 (w7 _ _ _ _) (eC _)) (qt (b9 y).le _)
 ·filter_upwards[bh 3,r6 H v,Ut.eventually (bh 1)] with X y Uh Qg
  let t:(0:O)<X:=mod_cast(show 0<X by omega)
  let g:=JO K y Uh (Sb (by linarith:Z9<=1) (by omega)) Qg
  let r:((kV K X (H X) (jf Z9 X)/X) *(P (X:O))^A)^2<=c*(((∑q∈bi 1 (jf Z9 X),(gQ X (H X) q:O))/X) *(P (X:O))^(2*K^2+1+2*A)):=by
   let d:=kx g (show 0<=(P (X:O))^(2*A)/(X:O)^2 by positivity)
   dsimp[c];convert d using 1 <;> try with_reducible_and_instances rfl
   ·rw[q3,kE,<-Bt,B7 A 2]
    ring
   ·rw[Em]
    field_simp
  let j:0<=(kV K X (H X) (jf Z9 X)/X) *(P (X:O))^A:=by
   apply kz (k2 (w7 _ _ _ _) t.le);exact qt (by linarith) _
  let w:=O.sqrt_le_sqrt r;simpa[O.sqrt_sq j] using w
def g7(H:N D)(p:Z):Z:=(H.image λa=>a % (p:D)).card
def d5(H:N D)(p:Z):O:=(1-(g7 H p:O)/(p:O))/(1-1/(p:O))^H.card
def g9(H:N D):O:=∏' p:zq,d5 H p
def qH(H:N D)(y:Z):O:=∏p∈XJ y,d5 H p
lemma CX(H:N D)(p:Z):g7 H p<=H.card:=N3
lemma Nh(s:Z){u:O}(y:0<=u)(v:u<=1):0<=(1-u)^s-(1-(s:O)*u)/\(1-u)^s-(1-(s:O)*u)<=(s:O)^2*u^2:=by
 induction s with
 | zero=>simp
 | succ s ih=>
  let x:(1-u)^(s+1)-(1-((s+1:Z):O)*u) =(1-u)*((1-u)^s-(1-(s:O)*u))+(s:O)*u^2:=by
   rw[qy,Ax,eF];ring
  rw[x];constructor
  ·exact jb (kz (by linarith) ih.1) (by positivity)
  ·let j:=kw ih.2 (by linarith:0<=1-u)
   let w:0<=(s:O)^2*u^2:=by positivity
   let z:(1-u)*((s:O)^2*u^2)<=(s:O)^2*u^2:=by nlinarith
   push_cast;nlinarith[u3 u,eC (α:=O) s]
lemma El(s:Z){p:Z}(j:2<=p):
 |(1-(s:O)/(p:O))/(1-1/(p:O))^s-1|<=((s:O)^2*(2:O)^s)/(p:O)^2:=by
 have v:(2:O)<=p:=by exact_mod_cast j
 have r:(0:O)<p:=by linarith
 have z:0<=(1:O)/p:=by positivity
 have e:(1:O)/p<=1/2:=(qk (by norm_num) v);have y:=Nh s z (by linarith);have w:(s:O)*(1/(p:O))=(s:O)/(p:O):=by ring
 rw[w] at y;have x:0<(1-(1:O)/p)^s:=qx (by linarith) _;have u:(1/2:O)^s<=(1-1/(p:O))^s:=qq (by norm_num) (by linarith) s
 have t:(1-(s:O)/(p:O))/(1-1/(p:O))^s<=1:=by apply(jy x).mpr;nlinarith[y.1]
 rw[j2 (by linarith:(1-(s:O)/(p:O))/(1-1/(p:O))^s-1<=0)]
 calc
  _=((1-1/(p:O))^s-(1-(s:O)/(p:O)))/(1-1/(p:O))^s:=by simp only[Kz,div_self x.ne'];ring
  _<=((s:O)^2*(1/(p:O))^2)/(1-1/(p:O))^s:=by apply js _ x.le;exact y.2
  _<=((s:O)^2*(1/(p:O))^2)/(1/2:O)^s:=div_le_div_of_nonneg_left (by positivity) (by positivity) u
  _=_:=by simp only[kE,qp];field_simp
lemma DY(H:N D){p:Z}(e:2*H.sup F4< p):g7 H p=H.card:=by
 apply zn;intro a z b u y
 let v:(p:D)∣a-b:=KP (KE.mp y)
 let UN:p∣(a-b).natAbs:=by simpa[Dy] using KU.mpr v
 let x:(a-b).natAbs< p:=by let w:=bs (f:=F4) z;let j:=bs (f:=F4) u;let t:=đ a b;omega
 exact u8.mp (ĉ.mp (VW UN x))
lemma F7(H:N D){p:Z}(x:2<=p) (Wi:2*H.sup F4< p):
 |d5 H p-1|<=((H.card:O)^2*(2:O)^H.card)/(p:O)^2:=by
 simpa[d5,DY H Wi] using
  El H.card x
lemma EI(H:N D):hf (λp:Z=>if p.Prime then d5 H p-1 else 0):=by
 have x:hf (λp:Z=>((H.card:O)^2*(2:O)^H.card)/(p:O)^2):=by
  simpa only[q1] using ((O.summable_one_div_nat_pow.mpr (by norm_num:1<2)).mul_left ((H.card:O)^2*(2:O)^H.card))
 apply x.of_norm_bounded_eventually_nat
 filter_upwards[bh (kp 2 (2*H.sup F4+1))] with p z
 split_ifs with y
 ·rw[en]
  exact F7 H (by omega) (by omega)
 ·simp only[norm_zero]
  positivity
lemma F9(H:N D):Nc (λp:zq=>d5 H p):=by
 apply(zq.multipliable_iff_multipliable_ite (d5 H)).mpr;let x:=O.multipliable_one_add_of_summable (EI H);apply x.congr;intro p
 split_ifs <;> ring
def iw(H:N D):Z:=∏a∈H,∏b∈H.erase a,(a-b).natAbs
lemma Br(H:N D):0< iw H:=by
 apply DF;intro a _;apply DF;intro b y;let x:b≠a:=(bz.mp y).1;exact Int.natAbs_pos.mpr (uB.mpr x.symm)
lemma sW{H:N D}{p:Z}{a b:D}(z:a∈H)(u:b∈H)(x:a≠b)(y:a % (p:D)=b % (p:D)):p∣iw H:=by
 let v:(p:D)∣a-b:=KP (KE.mp y)
 let UN:p∣(a-b).natAbs:=by simpa[Dy] using KU.mpr v
 exact UN.trans ((FR (λb=>(a-b).natAbs) (bz.mpr ⟨x.symm,u⟩)).trans (FR (λa=>∏b∈H.erase a,(a-b).natAbs) z))
lemma B8(H:N D){p:Z}(v:¬p∣iw H):g7 H p=H.card:=by
 apply zn;intro a z b u x;by_contra y;exact v (sW z u y x)
lemma O2(H:N D){M:Z} (y:∀a∈H,∀b∈H,(a-b).natAbs<=M):iw H<=M^(H.card*(H.card-1)):=by
 calc
  _<=∏a∈H,M^(H.card-1):=by
   apply KT;intro a x
   calc
    _<=∏_b∈H.erase a,M:=KT λb z=>y a x b (bz.mp z).2
    _=_:=by simp[N.card_erase_of_mem x]
  _=_:=by simp[<-Bt,B7]
lemma s8{x:O}(j:1/2<=x):
 |P x|<=2*|x-1|:=by
 let y:0<x:=by linarith
 by_cases u:1<=x
 ·rw[j1 (ej u),j1 (by linarith)]
  linarith[ei y]
 ·let v:x<=1:=le_of_not_ge u
  rw[j2 (O.log_nonpos y.le v),j2 (by linarith)];let z:=ei (kc.mpr y)
  rw[Ĭ] at z;let w:x⁻¹-1<=2*(1-x):=by let z:(1:O)/x<=2*(1-x)+1:=(jx y).mpr (by nlinarith);simpa[Dc] using(sub_le_iff_le_add).mpr z
  linarith
lemma Ga{u:O}(y:0<=u)(v:u<=1/2):
 |P (1-u)|<=2*u:=by
 let z:=s8 (x:=1-u) (by linarith);simpa[Ta,abs_neg,j1 y] using z
lemma Bv(H:N D){p:Z}(e:2<=p)(w:2*H.card<=p):1/2<=d5 H p:=by
 let t:(0:O)<p:=mod_cast(show 0<p by omega)
 let c:(2:O)*H.card<=p:=mod_cast w
 let r:(g7 H p:O)<=H.card:=mod_cast CX H p
 let x:(2:O)<=p:=mod_cast e
 let z:0<=1-(1:O)/p:=by let y:=qk (by norm_num:(0:O)<2) x;linarith
 let j:1-(1:O)/p<=1:=uA _ (by positivity)
 let u:(1-(1:O)/p)^H.card<=1:=pow_le_one₀ z j;let v:1/2<=1-(g7 H p:O)/p:=by let y:(g7 H p:O)/p<=1/2:=(jx t).mpr (by linarith);linarith
 unfold d5;let Ao:0<1-(1:O)/p:=by let y:=qk (by norm_num:(0:O)<2) x;linarith
 exact v.trans (le_div_self (by linarith) (qx Ao _) u)
lemma JQ(H:N D){p:Z}(x:2<=p) (z:2*H.card<=p)(y:¬p∣iw H):
 |P (d5 H p)|<=2*((H.card:O)^2*(2:O)^H.card)/(p:O)^2:=by
 let u:=s8 (Bv H x z)
 let v:|d5 H p-1|<=((H.card:O)^2*(2:O)^H.card)/(p:O)^2:=by
  simpa[d5,B8 H y] using
   El H.card x
 calc
  _<=2*|d5 H p-1|:=u
  _<=2*(((H.card:O)^2*(2:O)^H.card)/(p:O)^2):=by gcongr
  _=_:=by ring
lemma L6(H:N D){p:Z}(t:2<=p) (u:2*H.card<=p):
 |P (d5 H p)|<=4*(H.card:O)/(p:O):=by
 let x:(0:O)<p:=mod_cast(show 0<p by omega)
 let w:(2:O)<=p:=mod_cast t
 let r:(2:O)*H.card<=p:=mod_cast u
 let j:(g7 H p:O)<=H.card:=mod_cast CX H p
 let z:0<=(g7 H p:O)/p:=by positivity
 let v:(g7 H p:O)/p<=1/2:=(jx x).mpr (by linarith);let y:(1:O)/p<=1/2:=qk (by norm_num) w;let Vt:=Ga z v;let Vv:=Ga (by positivity:0<=(1:O)/p) y
 rw[d5,O.log_div (by linarith:(1-(g7 H p:O)/p)≠0) (qs _ (by linarith:(1-(1:O)/p)≠0)),bQe]
 calc
  _<=|P (1-(g7 H p:O)/p)| +
   |(H.card:O)*P (1-(1:O)/p)|:=abs_sub _ _
  _ = |P (1-(g7 H p:O)/p)| +(H.card:O)*|P (1-(1:O)/p)|:=by rw[ho,j1 (show(0:O)<=H.card from eC _)]
  _<=2*((g7 H p:O)/p)+(H.card:O)*(2*((1:O)/p)):=by gcongr
  _<=_:=by
   let e:=js j x.le
   calc
    _<=2*((H.card:O)/p)+(H.card:O)*(2*((1:O)/p)):=by gcongr
    _=_:=by ring
lemma CY{S:N Z}{y:Z}(q:0<y)(u:∀n∈S,y<n):(∑n∈S,(1:O)/(n:O)^2)<=1/(y:O):=by
 by_cases c:S = ∅
 ·subst S
  simp
 let x:=S.sup id;have t:S⊆bj y (x+1):=by intro n z;exact bw.mpr ⟨(u n z).le,Nat.lt_succ_iff.mpr (bs (f:=id) z)⟩
 have g:y<=x+1:=by obtain⟨n,z⟩:=VM.mpr c;exact(bw.mp (t z)).1.trans (bw.mp (t z)).2.le
 have Xw:(∑n∈bj y (x+1),((1:O)/(n:O)-1/((n:O)+1))) =1/(y:O)-1/(x+1:Z):=by
  rw[N.sum_Ico_eq_sub _ g]
  have e (k:Z):(∑n∈dI k,((1:O)/(n:O)-1/((n:O)+1))) =(1:O)/(0:Z)-1/(k:O):=by
   simpa only[Ax,eF] using
    N.sum_range_sub' (λn:Z=>(1:O)/(n:O)) k
  rw[e,e];ring
 have d (n:Z) (z:y<n):(1:O)/(n:O)^2<=(1:O)/((n:O)-1)-1/(n:O):=by
  have l:(1:O)<n:=by exact_mod_cast(show 1<n by omega)
  have w:(1:O)/((n:O)-1)-1/(n:O)=1/((n:O)*((n:O)-1)):=by field_simp[show(n:O)≠0 by linarith,show(n:O)-1≠0 by linarith];ring
  rw[w];apply qk (by positivity);nlinarith
 let T:=S.image (λn=>n-1);have b:h6 (λn:Z=>n-1) ↑S:=by intro n z m j v;have:=u n z;have:=u m j;change n-1=m-1 at v;omega
 have v:(∑n∈S,((1:O)/((n:O)-1)-1/(n:O)))=∑n∈T,((1:O)/(n:O)-1/((n:O)+1)):=by
  rw[dd b];apply dU rfl;intro n z;rw[J5 (by have:=u n z;omega),eF];congr 2;ring
 calc
  _<=∑n∈S,((1:O)/((n:O)-1)-1/(n:O)):=df λn z=>d n (u n z)
  _=_:=v
  _<=∑n∈bj y (x+1),((1:O)/(n:O)-1/((n:O)+1)):=by
   apply dg
   ·intro m j
    obtain⟨n,z,rfl⟩:=d1.mp j;have:=u n z;have a:n<=x:=bs (f:=id) z;simp only[bw];change y<=n-1/\n-1<x+1;omega
   ·intro n z _
    have r:(0:O)<n:=by exact_mod_cast(q.trans_le (bw.mp z).1)
    exact uC.mpr (qk r (by linarith))
  _=1/(y:O)-1/(x+1:Z):=Xw
  _<=_:=uA _ (by positivity)
lemma B9{x y:Z}(j:0<x)(c:1<y) (S:N Z)(u:∀p∈S,ZA p/\y< p/\p∣x):(∑p∈S,(1:O)/(p:O))<=P x/((y:O)*P y):=by
 have w:(0:O)<y:=by exact_mod_cast(show 0<y by omega)
 have t:(1:O)<y:=by exact_mod_cast c
 have WS:0<P (y:O):=ek t;have e:S⊆(fN x):=λp z=>AV.mpr ⟨(u p z).1,(u p z).2.2,j.ne'⟩
 have r:(∏p∈S,p)<=x:=eP j ((N.prod_dvd_prod_of_subset S (fN x) id e).trans (Nat.prod_primeFactors_dvd x))
 have Vf:(0:O)<∏p∈S,(p:O):=DF λp z=>by exact_mod_cast(u p z).1.pos
 have WT:(∑p∈S,P (p:O))<=P x:=by
  rw[<- Ħ (s:=S) (f:=λp:Z=>(p:O)) (λp z=>(ne_of_gt (by exact_mod_cast(u p z).1.pos:(0:O)<p)))]
  exact eh Vf (by simpa only[BD] using(show((∏p∈S,p:Z):O)<=(x:O) by exact_mod_cast r))
 calc
  _<=∑p∈S,P (p:O)/((y:O)*P y):=by
   apply df;intro p z;have v:(y:O)<=p:=by exact_mod_cast(u p z).2.1.le
   have WV:=eh w v
   calc
    _<=1/(y:O):=qk w v
    _=P (y:O)/((y:O)*P y):=by field_simp
    _<=_:=js WV (by positivity)
  _=(∑p∈S,P (p:O))/((y:O)*P y):=(dZ _ _ _).symm
  _<=_:=js WT (by positivity)
def jV(H:N D)(y:Z):O:=2*((H.card:O)^2*(2:O)^H.card)/(y:O) +4*(H.card:O)*P (iw H)/((y:O)*P y)
lemma Gb(H:N D){y:Z}(g:1<y) (w:2*H.card<=y)(S:N Z) (z:∀p∈S,ZA p/\y< p):(∑p∈S,|P (d5 H p)|)<=jV H y:=by
 let K:O:=2*((H.card:O)^2*(2:O)^H.card);have c:0<=K:=by dsimp[K];positivity
 have e:(∑p∈S,|P (d5 H p)|)<=(∑p∈S,K*(1/(p:O)^2))+∑p∈S.filter (λp=>p∣iw H),4*(H.card:O)*(1/(p:O)):=by
  rw[dc,<-dP];apply df;intro p x;by_cases u:p∣iw H
  ·simp only[u,kf]
   have d:=L6 H (z p x).1.two_le (w.trans (z p x).2.le)
   calc
    _<=4*(H.card:O)/(p:O):=d
    _<=K*(1/(p:O)^2)+4*(H.card:O)*(1/(p:O)):=by
     have r:0<=K*(1/(p:O)^2):=by positivity
     simpa only[q1] using (le_add_of_nonneg_left r:4*(H.card:O)*(1/(p:O))<=K*(1/(p:O)^2)+4*(H.card:O)*(1/(p:O)))
  ·simp only[u,ite_false,ji]
   simpa only[K,q1] using
    JQ H (z p x).1.two_le (w.trans (z p x).2.le) u
 have v:=CY (show 0<y by omega) (λp x=>(z p x).2)
 have t:=B9 (Br H) g (S.filter (λp=>p∣iw H)) (by intro p x;obtain⟨j,u⟩:=d0.mp x;exact⟨(z p j).1,(z p j).2,u⟩)
 calc
  _<=_:=e
  _=K*(∑p∈S,1/(p:O)^2) +4*(H.card:O)*(∑p∈S.filter (λp=>p∣iw H),1/(p:O)):=by
   rw[dE,dE]
  _<=K*(1/(y:O))+4*(H.card:O)*(P (iw H)/((y:O)*P y)):=by
   exact jJ (kw v c) (kw t (by positivity))
  _=_:=by unfold jV K;ring
def gd(H:N D)(y p:Z):O:=if p.Prime/\y<p then d5 H p else 1
def nW(H:N D)(y:Z):O:=∏' p:Z,gd H y p
lemma zO(H:N D){y:Z}(x:2*H.card<=y)(p:Z):0<gd H y p:=by
 unfold gd
 split_ifs with h
 ·let z:=Bv H h.1.two_le (x.trans h.2.le)
  linarith
 ·norm_num
lemma p7(H:N D){y:Z}(j:1<y) (u:2*H.card<=y):hf (λp:Z=>P (gd H y p))/\
 |∑' p:Z,P (gd H y p)|<=jV H y:=by
 have z (S:N Z):(∑p∈S,|P (gd H y p)|)<=jV H y:=by
  let v:=Gb H j u (S.filter (λp=>p.Prime/\y<p)) (λp w=>(d0.mp w).2)
  simpa[dc,gd,UB P,O.log_one,UB abs,Fa] using v
 let x:=Te (λp=>j0 (P (gd H y p))) z;refine⟨summable_abs_iff.mp x,?_⟩
 calc
  _<=∑' p:Z,|P (gd H y p)|:=by simpa[en] using HN (f:=λp:Z=>P (gd H y p)) (by simpa[en] using x)
  _<=_:=x.tsum_le_of_sum_le z
lemma CZ(H:N D){y:Z}(v:1<y) (x:2*H.card<=y):0<nW H y/\|P (nW H y)|<=jV H y:=by
 let z:=p7 H v x;let u:nW H y=eY (∑' p:Z,P (gd H y p)):=(O.rexp_tsum_eq_tprod (zO H x) z.1).symm
 rw[u,eg];exact⟨ef _,z.2⟩
lemma QX(H:N D){y:Z}(w:1<y) (u:2*H.card<=y)(oA:jV H y<=1):
 |nW H y-1|<=2*jV H y:=by
 obtain⟨v,x⟩:=CZ H w u;let z:=O.abs_exp_sub_one_le (x.trans oA);rw[ee v] at z;exact z.trans (kw x (by norm_num))
lemma vG(H:N D){y:Z}(t:1<y) (v:2*H.card<=y):g9 H=qH H y*nW H y:=by
 let x:Z->O:=λp=>if p∈XJ y then d5 H p else 1
 let z:Yv x (qH H y):=by
  let z:Yv x (∏p∈XJ y,x p):=hasProd_prod_of_ne_finset_one (s:=XJ y) (f:=x) (λp u=>kX u)
  simpa[x,qH,N.prod_ite_mem,N.inter_self] using z
 let w:=O.hasProd_of_hasSum_log (zO H v) (p7 H t v).1.hasSum
 let u:(λp=>x p*gd H y p) =(λp:Z=>if p.Prime then d5 H p else 1):=by
  funext p;simp[x,gd,B3]
  split_ifs <;> first | omega | simp_all
 let j:Yv (gd H y) (nW H y):=by simpa[nW,<-w.tprod_eq] using w
 let Tz:=z.mul j;rw[u] at Tz;simpa[g9,zq.tprod_eq_tprod_ite] using Tz.tprod_eq
def j7{s q:Z}[hP q](a:o s->Zl q):O:=∑x:Zl q,∏i:o s,if hN (x-a i) then (1:O) else 0
def dV{s q:Z}[hP q](a:o s->Zl q):O:=((q:O)/(fK q))^s*j7 a/q
lemma QY(q:Z)[hP q]:(∑x:Zl q,if hN x then (1:O) else 0)=((fK q):O):=by
 let y:(dn.filter λx:Zl q=>hN x) =dn.image (λx:(Zl q)ˣ=>(x:Zl q)):=by
  ext x;simp[d0,dC,Q5,d1];change hN x↔∃u:(Zl q)ˣ,(u:Zl q)=x;constructor
  ·rintro⟨u,z⟩
   exact⟨u,z⟩
  ·rintro⟨u,rfl⟩
   exact u.isUnit
 simp[<- dc,dX,qj,q0,y];rw[ED _ Units.val_injective,bo,Zl.card_units_eq_totient]
lemma IQ{q:Z}[hP q](x:Zl q):(∑a:Zl q,if hN (x-a) then (1:O) else 0)=((fK q):O):=by
 let y:=(hC.subLeft x).sum_comp (λa:Zl q=>if hN a then (1:O) else 0);exact y.trans (QY q)
lemma Sd(s q:Z)[hP q]:(∑a:o s->Zl q,j7 a)=(q:O)*((fK q):O)^s:=by
 unfold j7;rw[dT]
 have y (x:Zl q):(∑a:o s->Zl q,∏i:o s,if hN (x-a i) then (1:O) else 0) =((fK q):O)^s:=by
  calc
   _=∏_i:o s,∑b:Zl q,if hN (x-b) then (1:O) else 0:=(Ub (λ(_i:o s) (b:Zl q)=>if hN (x-b) then (1:O) else 0)).symm
   _=_:=by simp only[IQ,ET,bo,Ar]
 simp_rw[y];simp
lemma JR(s q:Z)[hP q]:(∑a:o s->Zl q,dV a)=(q:O)^s:=by
 let x:(q:O)≠0:=mod_cast f0 q
 let y:((fK q):O)≠0:=mod_cast(eT.mpr (nz q)).ne'
 unfold dV;rw[<-dZ,<-dE,Sd];rw[kE];field_simp
lemma Se{s m n:Z}[hP m][hP n](z:m.Coprime n)(a:o s->Zl (m*n)):j7 a =j7 (λi=>(DC z (a i)).1) *j7 (λi=>(DC z (a i)).2):=by
 let e:=DC z
 have t (y:Zl (m*n)):hN y↔hN (e y):=by
  constructor
  ·intro u
   exact u.map e.toMonoidHom
  ·intro u
   let w:=u.map e.symm.toMonoidHom;change hN (e.symm (e y)) at w;simpa[e.symm_apply_apply] using w
 have j (x:Zl (m*n)) (i:o s):(if hN (x-a i) then (1:O) else 0) =(if hN ((e x).1-(e (a i)).1) then (1:O) else 0) *(if hN ((e x).2-(e (a i)).2) then (1:O) else 0):=by
  simp[t,e.map_sub,hV.isUnit_iff,hV.fst_sub,hV.snd_sub]
  split_ifs <;> first | omega | simp_all
 unfold j7;simp_rw[j,AT]
 let v:=e.toEquiv.sum_comp (λx:Zl m× Zl n=>(∏i:o s,if hN (x.1-(e (a i)).1) then (1:O) else 0) *(∏i:o s,if hN (x.2-(e (a i)).2) then (1:O) else 0))
 change _=_ at v
 calc
  _=∑x:Zl m× Zl n,(∏i:o s,if hN (x.1-(e (a i)).1) then (1:O) else 0) *(∏i:o s,if hN (x.2-(e (a i)).2) then (1:O) else 0):=v
  _=_:=by
   rw[Tv]
   exact(ń (λx:Zl m=>∏i:o s,if hN (x-(e (a i)).1) then (1:O) else 0) (λx:Zl n=>∏i:o s,if hN (x-(e (a i)).2) then (1:O) else 0)).symm
lemma JT{s m n:Z}[hP m][hP n](x:m.Coprime n)(a:o s->Zl (m*n)):dV a =dV (λi=>(DC x (a i)).1) *dV (λi=>(DC x (a i)).2):=by
 rw[dV,Se x,Nat.totient_mul x];simp[dV,eB,mul_div_mul_comm,q3];ring
lemma Ru(s:Z)(x:o s->Prop)[DecidablePred x]:(∏i:o s,if x i then (1:O) else 0)=if ∀i,x i then 1 else 0:=by
 by_cases h:∀i,x i
 ·simp[h]
 ·rw[kX h]
  obtain⟨i,y⟩:=not_forall.mp h;exact N.prod_eq_zero (dC i) (kX y)
lemma Rw{s p:Z}[hP p](z:ZA p)(a:o s->Zl p):j7 a=(p:O)-(dn.image a).card:=by
 let:Fact p.Prime:=⟨z⟩;let y:(dn.filter λx:Zl p=>∀i,x≠a i)=dn \ dn.image a:=by ext x;simp[eq_comm]
 unfold j7;simp_rw[isUnit_iff_ne_zero,uB,Ru];simp[<- dc,dX,qj,q0,y];rw[N.card_sdiff_of_subset (FW _),J5]
 ·simp[Zl.card]
 ·exact bn (FW _)
lemma Gd{s p:Z}[hP p](x:ZA p)(a:o s->Zl p):dV a =(1-((dn.image a).card:O)/(p:O))/(1-1/(p:O))^s:=by
 let u:(p:O)≠0:=mod_cast x.ne_zero
 let z:(p:O)-1≠0:=uB.mpr (mod_cast x.ne_one);rw[dV,Rw x,Nat.totient_prime x];rw[J5 x.one_le,eF];let y:(1:O)-1/p=((p:O)-1)/p:=by field_simp
 rw[y];simp[kE];field_simp
def gR{s:Z}(a:o s->D)(q:Z):O:=if h:q=0 then 0 else
  let _:hP q:=⟨h⟩
  dV (λi=>(a i:Zl q))
lemma nD{s q:Z}[hP q](a:o s->D):gR a q=dV (λi=>(a i:Zl q)):=by
 simp[gR,dif_neg (f0 q)]
lemma Sh{s m n:Z}[hP m][hP n](x:m.Coprime n)(a:o s->D):gR a (m*n)=gR a m*gR a n:=by
 simp[nD];rw[JT x];simp[map_intCast,hV.fst_intCast,hV.snd_intCast]
lemma Sj{s:Z}(a:o s->D):gR a 1=1:=by
 have y (x:Zl 1):hN x:=by convert isUnit_one (M:=Zl 1) using 1;exact Ng.elim _ _
 simp only[nD,dV,j7,y,kf];simp
lemma Qt{s:Z}(a:o s->D)(x:N Z) (v:∀p∈x,ZA p):gR a (∏p∈x,p)=∏p∈x,gR a p:=by
 induction x using br with
 | empty=>simp[Sj]
 | @insert p x w ih=>
  let z:=v p (d4 p x);have u (q) (y:q∈x):=v q (d3 y);let r:hP p:=⟨z.ne_zero⟩
  let TK:hP (∏q∈x,q):=⟨VS.mpr (λq y=>(u q y).ne_zero)⟩
  let j:p.Coprime (∏q∈x,q):=e2.prod_right λq y=>by apply z.coprime_iff_not_dvd.mpr;intro t;let e:=((u q y).dvd_iff_eq z.ne_one).mp t;exact w (e.symm ▸ y)
  simp[zm w];rw[Sh j,ih u]
lemma Gh{s q:Z}[hP q](a:o s->Zl q):0<=j7 a:=by
 unfold j7;positivity
lemma SX{s q:Z}[hP q](a:o s->Zl q):j7 a<=(q:O):=by
 calc
  _<=∑_x:Zl q,(1:O):=by unfold j7;apply df;intro x _;exact Na (λ_ _=>by positivity) (λ_ _=>by split_ifs <;> norm_num)
  _=_:=by simp
lemma nF{s q:Z}[hP q](a:o s->Zl q):0<=dV a:=k2 (kz (by positivity) (Gh a)) (eC _)
lemma KX{s q:Z}[hP q](a:o s->Zl q):dV a<=(q:O)^s:=by
 let x:(0:O)<q:=mod_cast nz q
 let z:(1:O)<=(fK q):=mod_cast eT.mpr (nz q)
 let y:(q:O)/(fK q)<=q:=(jz x.le z);unfold dV
 calc
  _<=(q:O)^s*q/q:=js (kv (qq (by positivity) y s) (SX a) (Gh a) (by positivity)) x.le
  _=_:=mul_div_cancel_right₀ _ x.ne'
lemma JX(H:N D){q:Z}[hP q]:g7 H q=(H.image λa:D=>(a:Zl q)).card:=by
 let j:(H.image λa=>a % (q:D)).image (λa:D=>(a:Zl q)) =H.image (λa:D=>(a:Zl q)):=by
  rw[FX];congr 1;funext a;exact Zl.intCast_mod a q
 rw[<-j];symm;apply zn;intro a v b w y;obtain⟨z,_,rfl⟩:=d1.mp v;obtain⟨u,_,rfl⟩:=d1.mp w
 let x:=(Zl.intCast_eq_intCast_iff _ _ q).mp y;change(z % (q:D)) % (q:D)=(u % (q:D)) % (q:D) at x;simpa[Int.emod_emod] using x
lemma O4{s p:Z}(x:ZA p)(a:o s->D) (y:dq a):gR a p=d5 (dn.image a) p:=by
 let:hP p:=⟨x.ne_zero⟩;rw[nD,Gd x,d5,JX,FX,ED _ y,bo,Ar]
 rfl
lemma KY{s y:Z}(a:o s->D)(z:dq a):gR a (∏p∈XJ y,p)=qH (dn.image a) y:=by
 rw[Qt a _ (λp x=>(B3.mp x).2)];exact zk rfl λp x=>O4 (B3.mp x).2 a z
def vZ(h q c:Z):N Z:=(dI h).filter λn=>n%q=c
lemma K3(h:Z){q c:Z}(e:0<q)(w:c<q):h/q<=(vZ h q c).card/\(vZ h q c).card<=h/q+1:=by
 let v:(dI (h/q)).card<=(vZ h q c).card:=by
  apply EE (λk=>q*k+c)
  ·intro k j
   let z:=zr q (Nat.succ_le_of_lt (dA.mp j));let r:q*k+q<=q*(h/q):=by simpa[Nat.mul_succ] using z
   refine d0.mpr ⟨dA.mpr (by
    change q*k+c<h;let d:q*(h/q)<=h:=by simpa[B7] using VB h q
    omega),?_⟩
   simp[Jc,Nat.mul_mod_right,uJ,B2 w]
  ·intro k _ l _ x
   exact VV e (Ă x)
 let u:(vZ h q c).card<=(dI (h/q+1)).card:=by
  apply EE (λn=>n/q)
  ·intro n y
   let z:n/q<=h/q:=FT (dA.mp (d0.mp y).1).le;exact dA.mpr (by dsimp only;omega)
  ·intro n y m t x
   let WX:=(d0.mp y).2;let WZ:=(d0.mp t).2;let Wj:=Ay n q;let Wk:=Ay m q;change n/q=m/q at x;rw[x,WX] at Wj;rw[WZ] at Wk;omega
 simpa[N.card_range] using And.intro v u
def tO(a:D)(h q:Z)[hP q](r:Zl q):N (o h):=dn.filter λn=>(a:Zl q)+(n:Z)=r
lemma w8(a:D)(h q:Z)[hP q](r:Zl q):h/q<=(tO a h q r).card/\(tO a h q r).card<=h/q+1:=by
 have z (n:Z):(a:Zl q)+(n:Zl q)=r↔n%q=(r-(a:Zl q)).val:=by
  rw[<-eq_sub_iff_add_eq'];constructor
  ·intro x
   simpa[Č] using jk Zl.val x
  ·intro x
   apply Zl.val_injective q;simpa[Č] using x
 let v:(tO a h q r).card=(vZ h q (r-(a:Zl q)).val).card:=by
  apply N.card_bij (λ(n:o h) _=>(n:Z))
  ·intro n y
   refine d0.mpr ⟨dA.mpr n.isLt,?_⟩;exact(z n).mp (d0.mp y).2
  ·intro n _ m _ x
   exact wf x
  ·intro n y
   obtain⟨y,u⟩:=d0.mp y;refine⟨⟨n,dA.mp y⟩,?_,rfl⟩;exact d0.mpr ⟨dC _,(z n).mpr u⟩
 rw[v];exact K3 h (nz q) (Zl.val_lt _)
def jM{s h q:Z}(a:o s->D)(n:o s->o h):o s->Zl q:=λi=>(a i:Zl q)+(n i:Z)
lemma L7{s h q:Z}[hP q](a:o s->D)(r:o s->Zl q):(dn.filter λn:o s->o h=>jM a n=r).card=∏i:o s,(tO (a i) h q (r i)).card:=by
 let x:(dn.filter λn:o s->o h=>jM a n=r)=Aa (λi=>tO (a i) h q (r i)):=by ext n;simp[d0,dC,Q5,Qf,tO,funext_iff,jM]
 rw[x,ň]
lemma L9{s h q:Z}[hP q](a:o s->D) (f:(o s->Zl q)->O)(y:∀r,0<=f r):((h/q:Z):O)^s*(∑r,f r)<=(∑n:o s->o h,f (jM a n))/\(∑n:o s->o h,f (jM a n))<=((h/q+1:Z):O)^s*(∑r,f r):=by
 have z:(∑n:o s->o h,f (jM a n))=∑r:o s->Zl q,((dn.filter λn:o s->o h=>jM a n=r).card:O)*f r:=by
  rw[<-N.sum_fiberwise dn (jM (q:=q) a) (λn=>f (jM a n))];apply dU rfl;intro r _
  calc
   _=∑_n∈dn.filter (λn:o s->o h=>jM a n=r),f r:=by apply dU rfl;intro n u;rw[(d0.mp u).2]
   _=_:=by simp
 rw[z]
 have x (r:o s->Zl q):((h/q:Z):O)^s<=((dn.filter λn:o s->o h=>jM a n=r).card:O)/\((dn.filter λn:o s->o h=>jM a n=r).card:O)<=((h/q+1:Z):O)^s:=by
  rw[L7,BD];constructor
  ·calc
    _=∏_i:o s,((h/q:Z):O):=by simp
    _<=_:=AX (λ_ _=>by positivity) λi _=>by exact_mod_cast(w8 (a i) h q (r i)).1
  ·calc
    _<=∏_i:o s,((h/q+1:Z):O):=AX (λ_ _=>by positivity) λi _=>by exact_mod_cast(w8 (a i) h q (r i)).2
    _=_:=by simp
 simp only[dE];exact⟨df λr _=>kx (x r).1 (y r),df λr _=>kx (x r).2 (y r)⟩
def cw{s h:Z}(a:o s->D)(n:o s->o h):o s->D:=λi=>a i+(n i:Z)
lemma K4{s h:Z}(a:o s->D){i j:o s}(x:i≠j):(dn.filter λn:o s->o h=>cw a n i=cw a n j).card<=h^(s-1):=by
 let v:dp {k:o s // k≠j}=s-1:=by rw[Ň];simp
 calc
  _<=(dn:N ({k:o s // k≠j}->o h)).card:=by
   apply EE (λn k=>n k.val)
   ·intro n _
    exact dC _
   ·intro n r m e y
    let w:=jl y ⟨i,x⟩;let u:=(d0.mp r).2;let z:=(d0.mp e).2;funext k;by_cases t:k=j
    ·subst k
     unfold cw at u z;let c:(n i:Z)=(m i:Z):=jk wn w;apply wf;omega
    ·exact jl y ⟨k,t⟩
  _=_:=by simp[bo,VG,Ar,v]
lemma IT{s h:Z}(a:o s->D):(dn.filter λn:o s->o h=>¬ dq (cw a n)).card<=s^2*h^(s-1):=by
 let pairs:N (o s× o s):=dn.filter λij=>ij.1≠ij.2;let bad (ij:o s× o s):=dn.filter λn:o s->o h=>cw a n ij.1=cw a n ij.2
 let z:(dn.filter λn:o s->o h=>¬ dq (cw a n))⊆
  pairs.biUnion bad:=by
  intro n w;let y:=(d0.mp w).2;simp[dq,not_forall] at y;obtain⟨i,j,v,u⟩:=y;exact FN.mpr ⟨(i,j),d0.mpr ⟨dC _,u⟩,d0.mpr ⟨dC _,v⟩⟩
 calc
  _<=(pairs.biUnion bad).card:=bn z
  _<=pairs.card*h^(s-1):=N.card_biUnion_le_card_mul pairs bad _ λij x=>K4 a (d0.mp x).2
  _<=s^2*h^(s-1):=p2 _ (by
   calc
    pairs.card<=(dn:N (o s× o s)).card:=bm _ _
    _=_:=by simp[u0])
def aW{s h:Z}(a:o s->D):N (o s->o h):=dn.filter λn=>dq (cw a n)
def lV{s h:Z}(a:o s->D)(q:Z):O:=(∑n:o s->o h,gR (cw a n) q)/(h:O)^s
def fO{s h:Z}(a:o s->D)(q:Z):O:=(∑n∈aW (h:=h) a,gR (cw a n) q)/(h:O)^s
def i9{s h:Z}(a:o s->D):O:=(∑n∈aW (h:=h) a,g9 (dn.image (cw a n)))/(h:O)^s
lemma O5{s h q:Z}[hP q](a:o s->D)(n:o s->o h):gR (cw a n) q=dV (jM (q:=q) a n):=by
 rw[nD];congr 1;funext i;simp[cw,jM,Int.cast_add,Int.cast_natCast]
lemma w9{s h q:Z}[hP q](u:0<h)(w:q<=h) (a:o s->D):(1-(q:O)/h)^s<=lV (h:=h) a q/\lV (h:=h) a q<=(1+(q:O)/h)^s:=by
 let Sl:(0:O)<h:=mod_cast u
 let S8:(q:O)<=h:=mod_cast w
 let j:((h/q:Z):O)*(q:O)<=h:=mod_cast VB h q
 let y:(h:O)-(q:O)<=((h/q:Z):O)*(q:O):=by
  let z:=Ay h q;let v:=Ba h (nz q);let t:((h/q:Z):O)*(q:O)+(h%q:Z)=h:=mod_cast(by simpa[B7] using z:h/q*q+h%q=h)
  let e:((h%q:Z):O)<q:=mod_cast v
  linarith
 let x:=L9 (h:=h) a (@dV s q _) nF;rw[JR] at x;simp_rw[<-O5] at x;unfold lV;constructor
 ·calc
   _=((h:O)-(q:O))^s/(h:O)^s:=by rw[<-kE];congr 1;field_simp
   _<=(((h/q:Z):O)*(q:O))^s/(h:O)^s:=js (qq (uC.mpr S8) y s) (by positivity)
   _<=_:=by rw[q3];exact js x.1 (by positivity)
 ·calc
   _<=(((h/q+1:Z):O)*(q:O))^s/(h:O)^s:=by rw[q3];exact js x.2 (by positivity)
   _<=((h:O)+(q:O))^s/(h:O)^s:=js (qq (by positivity) (by push_cast;nlinarith) s) (by positivity)
   _=_:=by rw[<-kE];congr 1;field_simp
lemma r7{s h q:Z}[hP q](a:o s->D):fO (h:=h) a q<=lV (h:=h) a q:=by
 apply js _ (by positivity);apply dg (bq _ _);intro n _ _;rw[nD];exact nF _
lemma AH{s h q:Z}[hP q](z:0<h) (a:o s->D):lV (h:=h) a q-fO (h:=h) a q<=(s:O)^2*(q:O)^s/(h:O):=by
 by_cases w:s=0
 ·subst s
  let x:aW (h:=h) a=dn:=by ext n;simp[aW,dq]
  simp[lV,fO,x]
 let Sl:(0:O)<h:=mod_cast z
 let y:=N.sum_filter_add_sum_filter_not (dn:N (o s->o h)) (λn=>dq (cw a n)) (λn=>gR (cw a n) q)
 let v:(∑n∈dn.filter (λn:o s->o h=>¬dq (cw a n)),gR (cw a n) q)<=(s:O)^2*(h:O)^(s-1)*(q:O)^s:=by
  calc
   _<=((dn.filter λn:o s->o h=>¬dq (cw a n)).card:O) *(q:O)^s:=by
    simpa[qj] using N.sum_le_card_nsmul _ _ ((q:O)^s) (λn _=>by rw[nD];exact KX _)
   _<=_:=kx (mod_cast IT (h:=h) a) (by positivity)
 unfold lV fO aW;rw[<-Kz]
 calc
  _<=((s:O)^2*(h:O)^(s-1)*(q:O)^s)/(h:O)^s:=by apply js _ (by positivity);linarith[y]
  _=_:=by
   let u:(h:O)^s=(h:O)^(s-1)*(h:O):=by rw[<-qy];congr 1;omega
   rw[u];field_simp
def j9(s h q:Z):O:=
 |(1-(q:O)/h)^s-1| + |(1+(q:O)/h)^s-1| + (s:O)^2*(q:O)^s/h
lemma C4{s h q:Z}[hP q](x:0<h)(z:q<=h) (a:o s->D):
 |fO (h:=h) a q-1|<=j9 s h q:=by
 let w:=w9 x z a;let j:=AH (q:=q) x a;let u:=r7 (q:=q) (h:=h) a;unfold j9;apply hm.mpr;constructor
 ·let t:=neg_abs_le ((1-(q:O)/h)^s-1)
  let y:=j0 ((1+(q:O)/h)^s-1);linarith
 ·let e:=kg ((1+(q:O)/h)^s-1)
  let y:=j0 ((1-(q:O)/h)^s-1);let v:0<=(s:O)^2*(q:O)^s/h:=by positivity
  linarith
def dH(s M y:Z):O:=2*((s:O)^2*(2:O)^s)/(y:O) +4*(s:O)*((s*(s-1):Z):O)*P M/((y:O)*P y)
lemma EK{s M y:Z}(a:o s->D) (w:dq a)(d:1<y) (t:∀i j,(a i-a j).natAbs<=M):jV (dn.image a) y<=dH s M y:=by
 let v:(dn.image a).card=s:=by rw[ED _ w,bo,Ar]
 let u:=O2 (dn.image a) (M:=M) (by intro x r z c;obtain⟨i,_,rfl⟩:=d1.mp r;obtain⟨j,_,rfl⟩:=d1.mp c;exact t i j)
 rw[v] at u
 let e:P (iw (dn.image a))<=((s*(s-1):Z):O)*P M:=by
  rw[<-bQe];apply eh
  ·exact_mod_cast Br (dn.image a)
  ·exact_mod_cast u
 unfold jV dH;rw[v];apply jJ kk
 calc
  _<=4*(s:O)*(((s*(s-1):Z):O)*P M)/((y:O)*P y):=js (kw e (by positivity)) (kz (by positivity) (ej (mod_cast(show 1<=y by omega))))
  _=_:=by ring
def nI{s h:Z}(a:o s->D)(M:Z):Prop:=∀(n:o s->o h) i j,(cw a n i-cw a n j).natAbs<=M
lemma Cc(s:Z){M y:Z}(x:0<M)(z:1<y):0<=dH s M y:=by
 let Yp:0<=P (M:O):=ej (mod_cast x);let WS:0<=P (y:O):=ej (mod_cast(show 1<=y by omega));unfold dH;positivity
lemma C7{s h M y:Z}(a:o s->D) (z:1<y)(u:2*s<=y)(r:nI (h:=h) a M) (e:dH s M y<=1):
 |i9 (h:=h) a-fO (h:=h) a (ZR y)|<=2*dH s M y*fO (h:=h) a (ZR y):=by
 let:hP (ZR y):=⟨(Vi y).ne'⟩
 have t (n:o s->o h) (c:n∈aW a):
  |g9 (dn.image (cw a n))-gR (cw a n) (ZR y)|<=2*dH s M y*gR (cw a n) (ZR y):=by
  let x:=(d0.mp c).2;let w:(dn.image (cw a n)).card=s:=by rw[ED _ x,bo,Ar]
  let v:=EK (cw a n) x z (r n)
  let d:=QX (dn.image (cw a n)) z (by simpa[w] using u) (v.trans e)
  let j:0<=gR (cw a n) (ZR y):=by rw[nD];exact nF _
  rw[vG _ z (by simpa[w] using u),<-KY _ x,<-primorial_eq_prod_primesLE]
  calc
   _=gR (cw a n) (ZR y)*|nW (dn.image (cw a n)) y-1|:=by rw[<-V4,ho,j1 j]
   _<=gR (cw a n) (ZR y)*(2*dH s M y):=kw (d.trans (kw v (by norm_num))) j
   _=_:=by ring
 unfold i9 fO;rw[<-Kz,abs_div,j1 (by positivity:0<=(h:O)^s),<-dk]
 calc
  _<=(∑n∈aW a,|g9 (dn.image (cw a n))-gR (cw a n) (ZR y)|)/(h:O)^s:=js (bl _ _) (by positivity)
  _<=(∑n∈aW a,2*dH s M y*gR (cw a n) (ZR y))/(h:O)^s:=js (df t) (by positivity)
  _=_:=by rw[<-dE];ring
lemma Oe{s h M y:Z}(a:o s->D)(x:0<h) (j:0<M)(u:1<y)(v:2*s<=y)(e:nI (h:=h) a M) (w:dH s M y<=1)(z:ZR y<=h):
 |i9 (h:=h) a-1|<=j9 s h (ZR y) +2*dH s M y*(1+(ZR y:O)/h)^s:=by
 let:hP (ZR y):=⟨(Vi y).ne'⟩;let t:=Cc s j u
 calc
  _<=|i9 (h:=h) a-fO (h:=h) a (ZR y)| +
   |fO (h:=h) a (ZR y)-1|:=Uw _ _ _
  _<=2*dH s M y*fO (h:=h) a (ZR y) +j9 s h (ZR y):=jJ (C7 a u v e w) (C4 x z a)
  _<=2*dH s M y*(1+(ZR y:O)/h)^s +j9 s h (ZR y):=add_le_add_left (kw ((r7 (q:=ZR y) a).trans (w9 x z a).2) (show 0<=2*dH s M y from kz (by norm_num) t)) _
  _=_:=by ring
def jC(s:Z):O:=2*((s:O)+1)*P 4
def e8(s h:Z):Z:=⌊P h/jC s⌋₊
lemma lA(s:Z):0<jC s:=by unfold jC;positivity
lemma nQ(s:Z):bf (e8 s) bg bg:=uG.comp (bf.atTop_div_const (lA s) (h5.comp uF))
lemma EO(s:Z):bf (λh:Z=>(e8 s h:O)/P h) bg (𝓝 (1/jC s)):=by
 have x:=(tendsto_nat_floor_mul_div_atTop (a:=1/jC s) (one_div_nonneg.mpr (lA s).le)).comp (h5.comp (uF (R:=O)))
 simpa only[e8,one_div_mul_eq_div,dr] using x
lemma C8(s:Z):bf (λh:Z=>P h/(e8 s h:O)) bg (𝓝 (jC s)):=by
 simpa[inv_div,Dc,WF] using(EO s).inv₀ (one_div_ne_zero (lA s).ne')
lemma v7(s:Z){h:Z}(y:0<h):(ZR (e8 s h):O)^(s+1)<=(h:O)^(1/2:O):=by
 let Sl:(0:O)<h:=mod_cast y
 let u:0<=P (h:O):=ej (mod_cast y);let x:=eL (k2 u (lA s).le)
 change(e8 s h:O)<=P h/jC s at x;let v:=(kh (lA s)).mp x;let z:((e8 s h:O)*((s:O)+1))*P 4<=P h*(1/2):=by unfold jC at v;nlinarith
 calc
  _<=((4:O)^(e8 s h))^(s+1):=qq (by positivity) (mod_cast primorial_le_four_pow (e8 s h)) _
  _=eY (((e8 s h:O)*((s:O)+1))*P 4):=by rw[<-Bt,<-ee (by norm_num:(0:O)<4),<- Ď];rw[eg];push_cast;congr 1
  _<=_:=by rw[er Sl];exact ed.mpr z
lemma nC(s r:Z)(z:r<=s+1):bf (λh:Z=>(ZR (e8 s h):O)^r/(h:O)) bg (𝓝 0):=by
 let u:bf (λh:Z=>(h:O)^(-(1/2:O))) bg (𝓝 0):=(Ex (by norm_num:(0:O)<1/2)).comp uF
 apply Th uE u
 ·exact KG λh=>by positivity
 ·filter_upwards[bh 1] with h y
  let Sl:(0:O)<h:=mod_cast y
  calc
   _<=(ZR (e8 s h):O)^(s+1)/(h:O):=js (mod_cast(Nat.pow_le_pow_right (Vi (e8 s h)) z)) Sl.le
   _<=(h:O)^(1/2:O)/(h:O):=js (v7 s (by omega)) Sl.le
   _=_:=by let x:=h0 Sl (1/2:O) 1;norm_num only[ew,show(1/2:O)-1=-(1/2) by norm_num] at x;exact x.symm
lemma kW(s:Z):bf (λh:Z=>(ZR (e8 s h):O)/(h:O)) bg (𝓝 0):=by
 simpa[pow_one] using nC s 1 (by omega)
lemma yP(s:Z){K:Z}(y:0<K):bf (λh:Z=>P (K*h:Z)/(e8 s h:O)) bg (𝓝 (jC s)):=by
 let z:=uF (R:=O) |>.comp (nQ s)
 let u:bf (λh:Z=>P (K:O)/(e8 s h:O)) bg (𝓝 0):=by simpa[qD,jq,Pi.inv_apply,Aq] using z.inv_tendsto_atTop.const_mul (P (K:O))
 let x:=u.add (C8 s);rw[uJ] at x;apply x.congr'
 filter_upwards[bh 1] with h v
 rw[eB,TE (mod_cast y.ne') (mod_cast(show h≠0 by omega)),Ji]
lemma o7(s:Z){K:Z}(z:0<K):bf (λh:Z=>dH s (K*h) (e8 s h)) bg (𝓝 0):=by
 let y:=uF (R:=O) |>.comp (nQ s);let u:=h5.comp y
 let x:=(y.inv_tendsto_atTop.const_mul (2*((s:O)^2*(2:O)^s))).add (((yP s z).mul u.inv_tendsto_atTop).const_mul (4*(s:O)*((s*(s-1):Z):O)))
 simp[qD,ji] at x;convert x using 1;ext h;unfold dH;simp[jq,mul_inv_rev,Pi.inv_apply,Aq];ring
lemma IU(s:Z):bf (λh:Z=>j9 s h (ZR (e8 s h))) bg (𝓝 0):=by
 let y:=kW s;let v:=((uE (x:=(1:O)).sub y).pow s).sub (uE (x:=(1:O)))
 let w:=((uE (x:=(1:O)).add y).pow s).sub (uE (x:=(1:O)));let u:=(nC s s (by omega)).const_mul ((s:O)^2)
 let z:=(v.abs.add w.abs).add u;simp[uD,qp,sub_self,ji,Fa,qD] at z;convert z using 1;ext h;unfold j9;ring
def K5(s K h:Z):O:=j9 s h (ZR (e8 s h)) +2*dH s (K*h) (e8 s h)*(1+(ZR (e8 s h):O)/h)^s
lemma K6(s:Z){K:Z}(z:0<K):bf (K5 s K) bg (𝓝 0):=by
 let y:=(IU s).add (((o7 s z).const_mul 2).mul ((uE (x:=(1:O))).add (kW s) |>.pow s))
 simp[qD,uL,ji] at y;exact y
lemma AO(s:Z){K:Z}(z:0<K):∀ᶠ h:Z in bg,∀a:o s->D,nI (h:=h) a (K*h)->
  |i9 (h:=h) a-1|<=K5 s K h:=by
 let x:=(o7 s z).eventually (Fj (by norm_num:(0:O)<1));let y:=(kW s).eventually (Fj (by norm_num:(0:O)<1))
 filter_upwards[bh 1,(nQ s).eventually_ge_atTop 2,(nQ s).eventually_ge_atTop (2*s),x,y] with h w t u x y
 intro a v
 let XQ:ZR (e8 s h)<=h:=by
  let Sl:(0:O)<h:=mod_cast w
  let j:=(div_lt_one Sl).mp y;exact_mod_cast j.le
 exact Oe a (by omega) (pc z (by omega)) (by omega) u v x.le XQ
lemma Mb(s:Z){K:Z}(u:0<K){w:O}(y:0<w):∃x:Z,∀h≥ x,∀a:o s->D,nI (h:=h) a (K*h)->
  |i9 (h:=h) a-1| < w:=by
 let e:=(K6 s u).eventually (Fj y)
 let j:=(AO s u).and e;obtain⟨x,z⟩:=Filter.eventually_atTop.mp j;exact⟨x,λh v a t=>((z h v).1 a t).trans_lt (z h v).2⟩
end
section
lemma l8(s:O)(n:Z):0<=b6 n/((n:O)^s*P n):=by
 positivity
lemma C9(s:O)(n:Z):b6 n/((n:O)^s*P n)<=1/(n:O)^s:=by
 by_cases u:n<=1
 ·interval_cases n <;> simp
  positivity
 let y:(1:O)<n:=mod_cast(show 1<n by omega)
 let z:0<P (n:O):=ek y;let x:0<(n:O)^s:=ez (by linarith) _
 calc
  _<=P (n:O)/((n:O)^s*P n):=js b7 (q2 x z).le
  _=_:=by field_simp
lemma Gk(X:Z){s:O}(y:1<s):(∑p∈XJ X,1/(p:O)^s)<=P (u1 (s:W)).re:=by
 let z:hf (λn:Z=>b6 n/((n:O)^s*P n)):=(EG.mpr y).of_nonneg_of_le (l8 s) (C9 s)
 rw[HD y]
 calc
  _=∑p∈XJ X,b6 p/((p:O)^s*P p):=by apply dU rfl;intro p u;let x:=(B3.mp u).2;let v:P (p:O)≠0:=(ek (mod_cast x.one_lt)).ne';rw[KC x];field_simp
  _<=_:=hf.sum_le_tsum _ (λn _=>l8 s n) z
lemma Mc(X:Z)(w:2<=X):(∑p∈XJ X,(1:O)/p)<=eY 1*P (u1 ((1+1/P X:O):W)).re:=by
 have y:0<P (X:O):=ek (by exact_mod_cast w);have t:1<(1:O)+1/P X:=WW 1 (ql.mpr y)
 calc
  _<=∑p∈XJ X,eY 1*(1/(p:O)^(1+1/P X)):=by
   apply df;intro p z;have u:=(B3.mp z).2;have v:=(B3.mp z).1;have x:(0:O)<p:=by exact_mod_cast u.pos
   have XR:P (p:O)<=P (X:O):=eh x (by exact_mod_cast v);have j:(p:O)^(1/P X:O)<=eY 1:=by rw[er x];apply ed.mpr;simpa only[q1] using(jy y).mpr XR
   calc
    _=(p:O)^(1/P X:O)/(p:O)^(1+1/P X:O):=by rw[ep x,ew];field_simp
    _<=eY 1/(p:O)^(1+1/P X:O):=js j (by positivity)
    _=_:=by ring
  _=eY 1*(∑p∈XJ X,1/(p:O)^(1+1/P X:O)):=by rw[dE]
  _<=_:=kw (Gk X t) (ef _).le
lemma oW:∀ᶠ X:Z in bg,(∑p∈XJ X,(1:O)/p)<=eY 1*(1+P (P X)):=by
 let z:=h5.comp (uF (R:=O))
 let w:bf (λX:Z=>(1:O)+1/P X) bg (𝓝[>] 1):=by
  apply tendsto_nhdsWithin_iff.mpr;refine⟨?_,?_⟩
  ·simpa[Dc,ji,Pi.inv_apply,dr] using uE.add z.inv_tendsto_atTop
  ·filter_upwards[bh 2] with X x
   exact WW 1 (ql.mpr (ek (mod_cast x)))
 let y:bf (λs:O=>P (u1 (s:W)).re+P (s-1)) (𝓝[>] 1) (𝓝 0):=log_riemannZeta_add_log_sub_isLittleO_ofReal.tendsto_zero_of_tendsto uE
 let u:=(y.comp w).eventually (Fj (by norm_num:(0:O)<1))
 filter_upwards[u,bh 2] with X W9 x
 let v:P (u1 ((1+1/P X:O):W)).re<=1+P (P X):=by
  dsimp[Aq] at W9;rw[Fb,Dc,Ĭ] at W9;simp[Dc] at *
  linarith
 exact(Mc X x).trans (kw v (ef _).le)
open Asymptotics
lemma Ni:∃c>0,∃ u>0,∀z:W,z≠0->‖z‖<u->‖z*u1 (1+z)-1‖<=c*‖z‖:=by
 obtain⟨c,e,t⟩:=(differentiable_riemannZeta₁ 1).isBigO_sub.exists_pos
 let v:=t.bound;rw[Metric.eventually_nhds_iff] at v;obtain⟨u,y,x⟩:=v;refine⟨c,e,u,y,λz w j=>?_⟩;let d:(1:W)+z≠1:=by simpa using w
 let g:=@x (1+z) (by simpa[jp,Fb] using j);let r:z*u1 (1+z)=riemannZeta₁ (1+z):=by rw[riemannZeta_eq_inv_sub_mul d,Fb,<-ks,V3 w,qn]
 simpa[riemannZeta₁_one,Fb,r] using g
lemma En:∃c>0,∃ u>0,∀z:W,z≠0->‖z‖<u->‖z*u1 (1+z)-1‖<=c*‖z‖/\1/2<=‖z*u1 (1+z)‖/\‖z*u1 (1+z)‖<=3/2:=by
 obtain⟨c,j,u,y,w⟩:=Ni;refine⟨c,j,min u (1/(2*c)),lt_min y (by positivity),λz r v=>?_⟩;let t:=w z r (v.trans_le (min_le_left _ _))
 let XD:c*‖z‖<1/2:=by let e:=v.trans_le (min_le_right _ _);let d:=(HE (show 0<2*c by positivity)).mp e;nlinarith
 refine⟨t,?_,?_⟩
 ·let x:=Ej (1:W) (z*u1 (1+z))
  rw[qb,qh] at x;linarith
 ·let x:=Ej (z*u1 (1+z)) (1:W)
  rw[qb] at x;linarith
lemma q8{y:Type*}(s:N y)(f g:y->W) (B e:y->O)(v:∀i∈s,1<=B i) (d:∀i∈s,‖f i‖<=B i)(t:∀i∈s,‖g i‖<=B i) (j:∀i∈s,‖f i-g i‖<=e i):‖(∏i∈s,f i)-(∏i∈s,g i)‖<=(∏i∈s,B i)*(∑i∈s,e i):=by
 induction s using br with
 | empty=>simp
 | @insert a s w ih=>
  let Wm:∀i∈s,1<=B i:=λi x=>v i (d3 x);let u:∀i∈s,‖f i‖<=B i:=λi x=>d i (d3 x)
  let c:∀i∈s,‖g i‖<=B i:=λi x=>t i (d3 x);let z:∀i∈s,‖f i-g i‖<=e i:=λi x=>j i (d3 x);let XS:=v a (d4 _ _)
  let b:=t a (d4 _ _);let r:=j a (d4 _ _);let Wn:0<=e a:=(qa _).trans r;let TK:0<=∏i∈s,B i:=dF (λi x=>(Wm i x).trans' zero_le_one)
  let Yq:0<=∑i∈s,e i:=dj λi x=>(qa _).trans (z i x);let q:‖∏i∈s,f i‖<=∏i∈s,B i:=by rw[Bs];exact AX (λi _=>qa _) u
  let x:=ih Wm u c z;simp[zm w,FZ w]
  calc
   _=‖(f a-g a)*(∏i∈s,f i)+g a*((∏i∈s,f i)-(∏i∈s,g i))‖:=by congr 1;ring
   _<=‖f a-g a‖*‖∏i∈s,f i‖+‖g a‖*‖(∏i∈s,f i)-(∏i∈s,g i)‖:=by simpa[qT] using qR ((f a-g a)*(∏i∈s,f i)) (g a*((∏i∈s,f i)-(∏i∈s,g i)))
   _<=e a*(∏i∈s,B i)+B a*((∏i∈s,B i)*(∑i∈s,e i)):=by gcongr
   _<=(B a*(∏i∈s,B i))*(e a+∑i∈s,e i):=by nlinarith[kz Wn TK,kz (uC.mpr XS) (kz Wn TK)]
lemma O6{y:Type*}(s:N y)(f:y->W){B e:O}(x:1<=B)(u:∀i∈s,‖f i‖<=B)(z:∀i∈s,‖f i-1‖<=e):‖(∏i∈s,f i)-1‖<=B^s.card*(s.card*e):=by
 simpa[ET,dX,qj,N.prod_const_one,qp]
  using q8 s f (λ_=>1) (λ_=>B) (λ_=>e) (λ_ _=>x) u (by simpa using λ_ _=>x) z
def jc{x:Type*}(s:N x):N (N x):=by
 exact s.powerset.erase ∅
lemma tQ{x:Type*}{s S:N x}:S∈jc s↔(fP S)/\S⊆s:=by
 simp[jc,VM]
lemma K8{y:Type*}{s:N y}(x:s.Nonempty):(∑S∈jc s,(-1:D)^S.card)= -1:=by
 let h:=db s.powerset (λS=>(-1:D)^S.card) (N.empty_mem_powerset s)
 rw[N.sum_powerset_neg_one_pow_card_of_nonempty x] at h;simpa[N.card_empty,pow_zero,add_eq_zero_iff_eq_neg,jc] using h
lemma M5{y:Type*}(s:N y)(f:y->D){c:W}(z:c≠0):(∏i∈s,c^(f i))=c^(∑i∈s,f i):=by
 induction s using br with
 | empty=>simp
 | @insert a s x ih=>simp[zm x,FZ x,Vs z,ih]
def oX{x:Type*}(s:N x)(w:x->W):W:=∏S∈jc s,(∑i∈S,w i)^(-((-1:D)^S.card))
lemma Qv{a:W}(z:1/2<=‖a‖):‖a⁻¹-1‖<=2*‖a-1‖:=by
 let y:a≠0:=qc.mp (by linarith);let x:a⁻¹-1= -(a-1)/a:=by field_simp;ring
 rw[x,qS,qY];apply(jx (by linarith:0<‖a‖)).mpr;nlinarith[qa (a-1)]
def cV(u:O):W:=1+QS*(u:W)
@[simp] lemma Qj (u:O):(cV u).re=1:=by simp[cV]
lemma M6(u:O):‖cV u‖<=1+|u|:=by simpa[cV] using qR (1:W) (QS*(u:W))
lemma Sm{x:Type*}(S:N x)(u:x->O):(∑i∈S,cV (u i)).re=(S.card:O):=by simp
lemma xg{y:Type*}{S:N y}(z:(fP S))(u:y->O):1<=‖∑i∈S,cV (u i)‖:=by
 let v:(1:O)<=S.card:=mod_cast z.card_pos
 let x:=bd (∑i∈S,cV (u i));rw[Sm] at x;exact v.trans x
lemma s6{x:Type*}{S:N x}(y:(fP S))(u:x->O):∑i∈S,cV (u i)≠0:=qc.mp ((by norm_num:(0:O)<1).trans_le (xg y u))
lemma xB{x:Type*}(S:N x)(u:x->O){U:O}(z:∀i∈S,|u i|<=U):‖∑i∈S,cV (u i)‖<=S.card*(1+U):=by
 calc
  _<=∑i∈S,‖cV (u i)‖:=qi _ _
  _<=∑_i∈S,(1+U):=df λi y=>(M6 _).trans (by linarith[z i y])
  _=_:=by simp;ring
end
section
lemma I7{w:Type*}(s:N w)(f:w->W){e:O}(q:0<=e)(v:∀i∈s,‖f i‖<=2)(u:∀i∈s,‖f i-1‖<=e):‖(∏i∈s,f i)-1-(∑i∈s,(f i-1))‖<=(s.card:O)^2*2^s.card*e^2:=by
 induction s using br with
 | empty=>simp
 | @insert a s y ih=>
  have t:∀i∈s,‖f i‖<=2:=λi x=>v i (d3 x);have z:∀i∈s,‖f i-1‖<=e:=λi x=>u i (d3 x)
  have d:=v a (d4 _ _);have c:=u a (d4 _ _);have x:=ih t z;have b:‖∑i∈s,(f i-1)‖<=s.card*e:=by exact(qi _ _).trans (by simpa using df z)
  have g:0<=(s.card:O):=eC _;have r:(1:O)<=2^s.card:=qm (by norm_num);simp only[zm y,FZ y,Vy y,Ax,eF,qy]
  calc
   _=‖f a*((∏i∈s,f i)-1-(∑i∈s,(f i-1)))+(f a-1)*(∑i∈s,(f i-1))‖:=by congr 1;ring
   _<=‖f a‖*‖(∏i∈s,f i)-1-(∑i∈s,(f i-1))‖+‖f a-1‖*‖∑i∈s,(f i-1)‖:=by simpa only[qT] using qR (f a*((∏i∈s,f i)-1-(∑i∈s,(f i-1)))) ((f a-1)*(∑i∈s,(f i-1)))
   _<=2*((s.card:O)^2*2^s.card*e^2)+e*(s.card*e):=by gcongr
   _<=((s.card:O)+1)^2*(2^s.card*2)*e^2:=by
    have j:(s.card:O)<=(4*(s.card:O)+2)*2^s.card:=by nlinarith
    nlinarith[kx j (u3 e)]
lemma qI{a:W}{r:O}(y:‖a‖<=r):1-r<=‖1-a‖:=by
 let x:=Ej (1:W) a;rw[qb] at x;linarith
lemma l6{a:W}{r:O}(j:r<=1/2)(x:‖a‖<=r){σ:D}(z:σ=1∨σ= -1):‖(1-a)^σ-1‖<=2*r:=by
 let u:0<=r:=(qa _).trans x;let v:=qI x;let w:1-a≠0:=qc.mp (by linarith);obtain rfl | rfl:=z
 ·simpa[Df,Ta,qY] using x.trans (by linarith:r<=2*r)
 ·rw[Bu]
  let y:(1-a)⁻¹-1=a/(1-a):=by field_simp;ring
  rw[y,qS];apply(jx (by linarith:0<‖1-a‖)).mpr;nlinarith
lemma La{a:W}{r:O}(j:r<=1/2)(z:‖a‖<=r){σ:D}(y:σ=1∨σ= -1):‖(1-a)^σ-1+(σ:W)*a‖<=2*r^2:=by
 let u:0<=r:=(qa _).trans z;let v:=qI z;let w:1-a≠0:=qc.mp (by linarith);obtain rfl | rfl:=y
 ·simp;positivity
 ·simp[Bu,Int.cast_neg,Int.cast_one,neg_one_mul]
  let x:(1-a)⁻¹-1+-a=a^2/(1-a):=by field_simp;ring
  rw[x,qS,qe];apply(jx (by linarith:0<‖1-a‖)).mpr;nlinarith[u3 r,qa a,u3 (r-‖a‖)]
def l9{x:Type*}(s:N x)(σ:x->D) (a:x->W)(ρ:O):W:=(1+(ρ:W)*(∑i∈s,(σ i:W)*a i))*(∏i∈s,(1-a i)^(σ i))
lemma I8{v:Type*}(s:N v)(σ:v->D) (a:v->W){ρ r:O}(Q:0<=r)(j:r<=1/2) (Xb:0<=ρ)(t:ρ<=2)(XT:|ρ-1|<=2*r) (y:∀i∈s,σ i=1∨σ i= -1)(u:∀i∈s,‖a i‖<=r):‖l9 s σ a ρ-1‖<=
  ((1+s.card)*(4*(s.card:O)^2*2^s.card+2*s.card)+2*s.card+2*(s.card:O)^2)*r^2:=by
 let A:W:=∑i∈s,(σ i:W)*a i;let T:W:=∏i∈s,(1-a i)^(σ i);have e (i:v) (x:i∈s):‖(σ i:W)‖=1:=by rcases y i x with w | w <;> simp[w]
 have S:‖A‖<=s.card*r:=by
  apply(qi _ _).trans
  calc
   _<=∑_i∈s,r:=df λi x=>by rw[qT,e i x,qn];exact u i x
   _=_:=by simp
 have H:‖T-1+A‖<=(4*(s.card:O)^2*2^s.card+2*s.card)*r^2:=by
  have q:∀i∈s,‖(1-a i)^(σ i)‖<=2:=by intro i x;have w:=l6 j (u i x) (y i x);have l:=Ej ((1-a i)^(σ i)) (1:W);rw[qb] at l;linarith
  have d:=I7 s (λi=>(1-a i)^(σ i)) (by positivity:0<=2*r)
   q (λi x=>l6 j (u i x) (y i x))
  have c:‖∑i∈s,((1-a i)^(σ i)-1+(σ i:W)*a i)‖<=s.card*(2*r^2):=by exact(qi _ _).trans (by simpa using df (λi x=>La j (u i x) (y i x)))
  have z:T-1+A=(T-1-(∑i∈s,((1-a i)^(σ i)-1)))+(∑i∈s,((1-a i)^(σ i)-1+(σ i:W)*a i)):=by
   rw[dP];dsimp[A];ring
  rw[z];exact(qR _ _).trans ((jJ d c).trans (by ring_nf;rfl))
 have R:‖1+(ρ:W)*A‖<=1+s.card:=by
  calc
   _<=1+ρ*‖A‖:=by simpa only[qb,qT,bM,en,j1 Xb] using qR (1:W) ((ρ:W)*A)
   _<=1+2*(s.card*r):=by gcongr
   _<=1+s.card:=by nlinarith[eC (α:=O) s.card]
 have z:l9 s σ a ρ-1 =(1+(ρ:W)*A)*(T-1+A)+((ρ:W)-1)*A-(ρ:W)*A^2:=by dsimp[l9,A,T];ring
 rw[z]
 calc
  _<=‖1+(ρ:W)*A‖*‖T-1+A‖+‖(ρ:W)-1‖*‖A‖+‖(ρ:W)‖*‖A‖^2:=by have g:=qf ((1+(ρ:W)*A)*(T-1+A)+((ρ:W)-1)*A) ((ρ:W)*A^2);have b:=qR ((1+(ρ:W)*A)*(T-1+A)) (((ρ:W)-1)*A);simp only[qT,qe] at g b;linarith
  _<=(1+s.card)*((4*(s.card:O)^2*2^s.card+2*s.card)*r^2)+(2*r)*(s.card*r)+2*(s.card*r)^2:=by
   have Y0:‖(ρ:W)‖<=2:=by simpa only[bM,en,j1 Xb] using t
   have Y1:‖(ρ:W)-1‖<=2*r:=by exact_mod_cast XT
   gcongr
  _=_:=by ring
lemma AY{z:W}(e:z.re<=0):‖bG z-1‖<=‖z‖:=by
 have v (t:O):HasDerivAt (λt:O=>bG ((t:W)*z))
  (bG ((t:W)*z)*z) t:=by
  simpa using((bN.hasDerivAt (x:=t)).mul_const z).cexp
 have u (t:O) (j:t∈hW.Ico (0:O) 1):‖bG ((t:W)*z)*z‖<=‖z‖:=by
  rw[qT,bK]
  let w:eY ((t:W)*z).re<=1:=by
   rw[Ā]
   simpa[bI,bX,bP,uL,uD]
    using mul_nonpos_of_nonneg_of_nonpos j.1 e
  exact mul_le_of_le_one_left (qa z) w
 simpa[bV,qn,X8,uL,nf] using norm_image_sub_le_of_norm_deriv_le_segment_01' (λt _=>(v t).hasDerivWithinAt) u
def bY{x:Type*}(p:Z)(z:x->W)(S:N x):W:=bG (-(P p:W)*(∑i∈S,z i))
lemma Bw{x:Type*}{p:Z}(u:1<=p) (z:x->W)(S:N x)(w:∀i∈S,0<=(z i).re):‖bY p z S‖<=1:=by
 rw[bY,bK,Ā];have y:0<=P (p:O):=ej (by exact_mod_cast u);have v:0<=∑i∈S,(z i).re:=dj w
 simpa only[bI,bJ,bX,Ug,bP,Va,uL,uD,zd]
  using HI (neg_nonpos.mpr y) v
lemma Bz{y:Type*}{p:Z}(v:1<=p) (z:y->W)(S:N y)(j:∀i∈S,0<=(z i).re):‖bY p z S-1‖<=P p*(∑i∈S,‖z i‖):=by
 have x:0<=P (p:O):=ej (by exact_mod_cast v)
 have u:(-(P p:W)*(∑i∈S,z i)).re<=0:=by
  have w:0<=∑i∈S,(z i).re:=dj j
  simpa only[bI,bJ,bX,Ug,bP,Va,uL,uD,zd]
   using HI (neg_nonpos.mpr x) w
 calc
  _<=‖-(P p:W)*(∑i∈S,z i)‖:=AY u
  _=P p*‖∑i∈S,z i‖:=by rw[qT,qY,bM,en,j1 x]
  _<=_:=kw (qi _ _) x
@[simp] lemma nY {ι:Type*} (p:Z) (S:N ι):bY p (λ_=>(0:W)) S=1:=by simp[bY]
def kB{x:Type*}(p δ:Z)(A:N (N x))(z:x->W):W:=1+((p:W)-δ)⁻¹*(∑S∈A,(-1:W)^S.card*bY p z S)
def jG{x:Type*}(p δ:Z)(A B:N (N x))(z:x->W):W:=kB p δ A z*∏S∈B,(1-(p:W)⁻¹*bY p z S)^((-1:D)^S.card)
lemma qJ(n:Z):(-1:D)^n=1∨(-1:D)^n= -1:=by
 rcases Nat.even_or_odd n with h | h
 ·exact Or.inl h.neg_one_pow
 ·exact Or.inr h.neg_one_pow
lemma kM{x:Type*}{p:Z}(y:1<=p) (z:x->W)(S:N x)(u:∀i∈S,0<=(z i).re):‖(p:W)⁻¹*bY p z S‖<=(p:O)⁻¹:=by
 rw[qT,Bo,bL];exact mul_le_of_le_one_right (by positivity) (Bw y z S u)
lemma v8{p δ:Z}(v:2<=p)(z:δ<=1):0<(p:O)-δ/\((p:O)-δ)⁻¹<=2*(p:O)⁻¹/\0<=(p:O)/((p:O)-δ)/\(p:O)/((p:O)-δ)<=2/\
   |(p:O)/((p:O)-δ)-1|<=2*(p:O)⁻¹:=by
 let t:(2:O)<=p:=mod_cast v
 let j:(δ:O)<=1:=mod_cast z
 let w:(0:O)<=δ:=by positivity
 let u:(0:O)<p:=by linarith
 let x:(0:O)<p-δ:=by linarith
 refine⟨x,?_,by positivity,?_,?_⟩
 ·rw[WD,<-jq]
  apply(jr x u).mpr;linarith
 ·exact(jx x).mpr (by linarith)
 ·let y:(p:O)/(p-δ)-1=δ/(p-δ):=by field_simp;ring
  rw[y,j1 (by positivity)];change(δ:O)/((p:O)-δ)<=2/(p:O);apply(jr x u).mpr;nlinarith
lemma Ry{y:Type*}{p δ:Z}(u:2<=p)(x:δ<=1) (A:N (N y))(z:y->W):jG p δ A A z=l9 A (λS=>(-1:D)^S.card) (λS=>(p:W)⁻¹*bY p z S)
  ((p:O)/((p:O)-δ)):=by
 let w:(p:W)≠0:=mod_cast(by omega:p≠0)
 let v:(p:W)-(δ:W)≠0:=mod_cast(v8 u x).1.ne'
 unfold jG kB l9;congr 1;push_cast;rw[dE,dE];congr 1;apply dU rfl;intro S _;field_simp
lemma Da{v:Type*}{p δ:Z}(u:2<=p)(x:δ<=1) (A:N (N v))(z:v->W)(t:∀S∈A,∀i∈S,0<=(z i).re):‖jG p δ A A z-1‖<=((1+A.card)*(4*(A.card:O)^2*2^A.card+2*A.card)+2*A.card+2*(A.card:O)^2)/(p:O)^2:=by
 rw[Ry u x];let y:=v8 u x
 let j:(p:O)⁻¹<=1/2:=by
  rw[WD];apply(jr (mod_cast(by omega:0<p)) (by norm_num)).mpr;let e:(2:O)<=p:=mod_cast u
  linarith
 simpa[WN,jq] using
  I8 A (λS=>(-1:D)^S.card) (λS=>(p:W)⁻¹*bY p z S) (by positivity) j y.2.2.1 y.2.2.2.1 y.2.2.2.2 (λS _=>qJ S.card) (λS w=>kM (by omega) z S (t S w))
lemma Oi{a b:W}(z:‖a‖<=1/2)(u:‖b‖<=1/2){σ:D}(y:σ=1∨σ= -1):‖(1-a)^σ-(1-b)^σ‖<=4*‖a-b‖:=by
 have v:=qI z;have w:=qI u;have j:1-a≠0:=qc.mp (by linarith);have t:1-b≠0:=qc.mp (by linarith);obtain rfl | rfl:=y
 ·simp only[Df]
  have x:(1-a)-(1-b)= -(a-b):=by ring
  rw[x,qY];nlinarith[qa (a-b)]
 ·simp only[Bu]
  have x:(1-a)⁻¹-(1-b)⁻¹=(a-b)/((1-a)*(1-b)):=by field_simp;ring
  rw[x,qS,qT];have e:1/4<=‖1-a‖*‖1-b‖:=by nlinarith
  apply(jx (by positivity:0<‖1-a‖*‖1-b‖)).mpr;nlinarith[qa (a-b)]
lemma oF{p:Z}(x:2<=p):(p:O)⁻¹<=1/2:=by
 rw[WD];apply(jr (mod_cast(by omega:0<p)) (by norm_num)).mpr;let y:(2:O)<=p:=mod_cast x
 linarith
lemma Oj{u:Type*}{p δ:Z}(w:2<=p)(x:δ<=1) (A:N (N u))(z:u->W)(j:∀S∈A,∀i∈S,0<=(z i).re):‖kB p δ A z‖<=eY (2*A.card*(p:O)⁻¹):=by
 let t:‖∑S∈A,(-1:W)^S.card*bY p z S‖<=A.card:=by
  apply(qi _ _).trans
  calc
   _<=∑_S∈A,(1:O):=df λS v=>by
    simpa[qT,qe,qY,qb,qp,qn]
     using Bw (by omega) z S (j S v)
   _=_:=by simp
 let y:=v8 w x
 let e:‖((p:W)-δ)⁻¹‖<=2*(p:O)⁻¹:=by
  rw[Bo,<-bS p,<-bS δ,<-ba,bM,en,jH y.1]
  exact y.2.1
 calc
  _<=1+‖((p:W)-δ)⁻¹‖*‖∑S∈A,(-1:W)^S.card*bY p z S‖:=by
   simpa[kB,qb,qT] using qR (1:W) (((p:W)-δ)⁻¹*(∑S∈A,(-1:W)^S.card*bY p z S))
  _<=1+(2*(p:O)⁻¹)*A.card:=by gcongr
  _=2*A.card*(p:O)⁻¹+1:=by ring
  _<=_:=U2 _
lemma Ol{x:Type*}{p:Z}(w:2<=p) (B:N (N x))(z:x->W)(j:∀S∈B,∀i∈S,0<=(z i).re):‖∏S∈B,(1-(p:W)⁻¹*bY p z S)^((-1:D)^S.card)‖<=eY (2*B.card*(p:O)⁻¹):=by
 have u (S:N x) (y:S∈B):‖(1-(p:W)⁻¹*bY p z S)^((-1:D)^S.card)‖<=eY (2*(p:O)⁻¹):=by
  let t:=l6 (oF w) (kM (by omega) z S (j S y)) (qJ S.card)
  let v:=Ej ((1-(p:W)⁻¹*bY p z S)^((-1:D)^S.card)) (1:W);rw[qb] at v;exact(show _<=2*(p:O)⁻¹+1 by linarith).trans (U2 _)
 calc
  _<=∏_S∈B,eY (2*(p:O)⁻¹):=by rw[Bs];exact AX (λ_ _=>qa _) u
  _=eY (2*B.card*(p:O)⁻¹):=by rw[<- zw];congr 1;simp[dX,qj];ring
lemma Om{v:Type*}{p δ:Z}(y:2<=p)(x:δ<=1) (A B:N (N v))(z:v->W)(u:∀i,0<=(z i).re):‖jG p δ A B z‖<=eY (2*(A.card+B.card)*(p:O)⁻¹):=by
 rw[jG,qT]
 calc
  _<=eY (2*A.card*(p:O)⁻¹)*eY (2*B.card*(p:O)⁻¹):=kv (Oj y x A z (λ_ _ i _=>u i)) (Ol y B z (λ_ _ i _=>u i)) (qa _) (ef _).le
  _=_:=by rw[<-eZ];congr 1;ring
lemma Md{x:Type*}[Y x]{p δ:Z} (t:2<=p)(u:δ<=1)(A:N (N x)) (z:x->W)(r:∀i,0<=(z i).re):‖kB p δ A z-kB p δ A (λ_=>0)‖<=2*A.card*(p:O)⁻¹*P p*(∑i,‖z i‖):=by
 have w:0<=P (p:O):=ej (by exact_mod_cast(by omega:1<=p));have e (S:N x):∑i∈S,‖z i‖<=∑i,‖z i‖:=VE (λ_=>qa _)
 have j (S:N x):‖bY p z S-1‖<=P p*(∑i,‖z i‖):=(Bz (by omega) z S (λi _=>r i)).trans (kw (e S) w)
 have v:=v8 t u
 have d:‖((p:W)-δ)⁻¹‖<=2*(p:O)⁻¹:=by
  rw[Bo,<-bS p,<-bS δ,<-ba,bM,en,jH v.1]
  exact v.2.1
 have y:kB p δ A z-kB p δ A (λ_=>0) =((p:W)-δ)⁻¹*∑S∈A,(-1:W)^S.card*(bY p z S-1):=by
  simp only[kB,nY,q0,dk,q4];ring
 rw[y,qT]
 have c:‖∑S∈A,(-1:W)^S.card*(bY p z S-1)‖<=A.card*(P p*(∑i,‖z i‖)):=by
  apply(qi _ _).trans
  calc
   _<=∑_S∈A,P p*(∑i,‖z i‖):=df λS _=>by simpa only[qT,qe,qY,qb,qp,qn] using j S
   _=_:=by simp
 calc
  _<=(2*(p:O)⁻¹)*(A.card*(P p*(∑i,‖z i‖))):=by gcongr
  _=_:=by ring
lemma Me{x:Type*}[Y x]{p:Z} (u:2<=p)(B:N (N x))(z:x->W)(v:∀i,0<=(z i).re):‖(∏S∈B,(1-(p:W)⁻¹*bY p z S)^((-1:D)^S.card)) -
  (∏S∈B,(1-(p:W)⁻¹)^((-1:D)^S.card))‖<=eY (2*B.card*(p:O)⁻¹)*(4*B.card*(p:O)⁻¹*P p*(∑i,‖z i‖)):=by
 let t:0<=P (p:O):=ej (mod_cast(by omega:1<=p));have q (S:N x):∑i∈S,‖z i‖<=∑i,‖z i‖:=VE (λ_=>qa _)
 have d (S:N x):‖bY p z S-1‖<=P p*(∑i,‖z i‖):=(Bz (by omega) z S (λi _=>v i)).trans (kw (q S) t)
 have j (w:x->W) (l:∀i,0<=(w i).re) (S:N x):‖(1-(p:W)⁻¹*bY p w S)^((-1:D)^S.card)‖<=eY (2*(p:O)⁻¹):=by
  let y:=l6 (oF u) (kM (by omega) w S (λi _=>l i)) (qJ S.card)
  let b:=Ej ((1-(p:W)⁻¹*bY p w S)^((-1:D)^S.card)) (1:W);rw[qb] at b;exact(show _<=2*(p:O)⁻¹+1 by linarith).trans (U2 _)
 have g (S:N x):‖(1-(p:W)⁻¹)^((-1:D)^S.card)‖<=eY (2*(p:O)⁻¹):=by simpa[nY,q0] using j (λ_=>0) (by simp) S
 have c (S:N x):‖(1-(p:W)⁻¹*bY p z S)^((-1:D)^S.card)-(1-(p:W)⁻¹)^((-1:D)^S.card)‖<=4*(p:O)⁻¹*P p*(∑i,‖z i‖):=by
  let e:=(kM (by omega:1<=p) z S (λi _=>v i)).trans (oF u);let r:‖(p:W)⁻¹‖<=1/2:=by simpa[Bo,bL] using oF u
  calc
   _<=4*‖(p:W)⁻¹*bY p z S-(p:W)⁻¹‖:=Oi e r (qJ S.card)
   _=4*(p:O)⁻¹*‖bY p z S-1‖:=by rw[<-V4,qT,Bo,bL,ks]
   _<=4*(p:O)⁻¹*(P p*(∑i,‖z i‖)):=kw (d S) (by positivity)
   _=_:=by ring
 let y:=q8 B (λS=>(1-(p:W)⁻¹*bY p z S)^((-1:D)^S.card)) (λS=>(1-(p:W)⁻¹)^((-1:D)^S.card)) (λ_=>eY (2*(p:O)⁻¹)) (λ_=>4*(p:O)⁻¹*P p*(∑i,‖z i‖)) (λ_ _=>BB (by positivity)) (λS _=>j z v S)
  (λS _=>g S) (λS _=>c S)
 let a:∏_S∈B,eY (2*(p:O)⁻¹)=eY (2*B.card*(p:O)⁻¹):=by rw[<- zw];congr 1;simp[dX,qj];ring
 rw[a] at y;convert y using 1;simp[dX,qj];ring
lemma Mh{u:Type*}[Y u]{p δ:Z} (y:2<=p)(x:δ<=1)(A B:N (N u)) (z:u->W)(j:∀i,0<=(z i).re):‖jG p δ A B z-jG p δ A B (λ_=>0)‖<=eY (2*(A.card+B.card)*(p:O)⁻¹)*((2*A.card+4*B.card)*(p:O)⁻¹*P p*(∑i,‖z i‖)):=by
 let T:=λw:u->W=>∏S∈B,(1-(p:W)⁻¹*bY p w S)^((-1:D)^S.card);let d:=Ol y B z (λ_ _ i _=>j i)
 let Y3:‖T z-T (λ_=>0)‖<=eY (2*B.card*(p:O)⁻¹)*(4*B.card*(p:O)⁻¹*P p*(∑i,‖z i‖)):=by simpa[T,nY,q0] using Me y B z j
 let r:=Oj y x A (λ_=>0) (by simp)
 let e:=Md y x A z j;let c:0<=P (p:O):=ej (mod_cast(by omega:1<=p));let XZ:1<=eY (2*A.card*(p:O)⁻¹):=BB (by positivity)
 let v:jG p δ A B z-jG p δ A B (λ_=>0) =(kB p δ A z-kB p δ A (λ_=>0))*T z +kB p δ A (λ_=>0)*(T z-T (λ_=>0)):=by dsimp[jG,T];ring
 rw[v]
 calc
  _<=‖kB p δ A z-kB p δ A (λ_=>0)‖*‖T z‖+‖kB p δ A (λ_=>0)‖*‖T z-T (λ_=>0)‖:=by
   simpa[qT] using qR ((kB p δ A z-kB p δ A (λ_=>0))*T z) (kB p δ A (λ_=>0)*(T z-T (λ_=>0)))
  _<=(2*A.card*(p:O)⁻¹*P p*(∑i,‖z i‖))*eY (2*B.card*(p:O)⁻¹)+ eY (2*A.card*(p:O)⁻¹)*(eY (2*B.card*(p:O)⁻¹)*(4*B.card*(p:O)⁻¹*P p*(∑i,‖z i‖))):=by gcongr
  _<=eY (2*A.card*(p:O)⁻¹)*((2*A.card*(p:O)⁻¹*P p*(∑i,‖z i‖))*eY (2*B.card*(p:O)⁻¹))+ eY (2*A.card*(p:O)⁻¹)*(eY (2*B.card*(p:O)⁻¹)*(4*B.card*(p:O)⁻¹*P p*(∑i,‖z i‖))):=by
   let t:0<=(2*(A.card:O)*(p:O)⁻¹*P p*(∑i,‖z i‖))*eY (2*B.card*(p:O)⁻¹):=by positivity
   exact jJ (le_mul_of_one_le_left t XZ) kk
  _=_:=by rw[show 2*((A.card:O)+B.card)*(p:O)⁻¹=2*A.card*(p:O)⁻¹+2*B.card*(p:O)⁻¹ by ring,eZ];ring
end
section
def cP{x y:Type*}[Y x](b:x->y)(R:N y):N (N x):=by
 exact R.biUnion λr=>jc (dn.filter λi=>b i=r)
lemma n8{v w:Type*}[Y v](b:v->w) (R:N w)(S:N v):S∈cP b R↔(fP S)/\∃r∈R,∀i∈S,b i=r:=by
 simp[cP,FN,tQ];constructor
 ·rintro⟨r,u,y,x⟩
  exact⟨y,r,u,λi z=>(d0.mp (x z)).2⟩
 ·rintro⟨y,r,u,x⟩
  exact⟨r,u,y,λi z=>d0.mpr ⟨dC _,x i z⟩⟩
lemma p8{z y:Type*}[Y z](b:z->y){r s:y}(u:r≠s):Disjoint (jc (dn.filter λi=>b i=r))
  (jc (dn.filter λi=>b i=s)):=by
 apply bp.mpr;intro S X0 v;rcases tQ.mp X0 with ⟨j,w⟩
 let t:=(tQ.mp v).2;rcases j with ⟨i,x⟩
 exact u ((d0.mp (w x)).2.symm.trans (d0.mp (t x)).2)
lemma oc{z y:Type*}[Y z](b:z->y) (R:N y)(v:∀r∈R,∃i,b i=r):(∑S∈cP b R,(-1:D)^S.card)= -(R.card:D):=by
 rw[cP,N.sum_biUnion]
 ·have j (r:y) (x:r∈R):(dn.filter λi=>b i=r).Nonempty:=by
   rcases v r x with ⟨i,w⟩
   exact⟨i,d0.mpr ⟨dC _,w⟩⟩
  calc
   _=∑_r∈R,(-1:D):=dU rfl (λr x=>K8 (j r x))
   _=_:=by simp
 ·intro r _ s _ u
  exact p8 b u
lemma dK{v w:Type*}[Y v][QF w](b:v->w) (S:N v):S∈cP b (dn.image b)↔(fP S)/\∀i∈S,∀j∈S,b i=b j:=by
 rw[n8];constructor
 ·rintro⟨z,r,_,x⟩
  exact⟨z,λi y j u=>(x i y).trans (x j u).symm⟩
 ·rintro⟨z,x⟩
  rcases z with ⟨i,y⟩
  exact⟨⟨i,y⟩,b i,FO _ (dC _),λj u=>x j u i y⟩
lemma Lb{y x:Type*}[Y y](p δ:Z)(b:y->x)(R:N x)(z:∀r∈R,∃i,b i=r):kB p δ (cP b R) (λ_=>0) =1-((p:W)-δ)⁻¹*(R.card:W):=by
 let u:(∑S∈cP b R,(-1:W)^S.card)= -(R.card:W):=mod_cast oc b R z
 simp[kB,nY,q0,u];ring
lemma s9{x y z:Type*}[Y x](p δ:Z)(b:x->y)(R:N y)(c:x->z)(T:N z) (u:∀r∈R,∃i,b i=r)(v:∀t∈T,∃i,c i=t) (w:1-(p:W)⁻¹≠0):jG p δ (cP b R) (cP c T) (λ_=>0) =
  (1-((p:W)-δ)⁻¹*(R.card:W))*(1-(p:W)⁻¹)^(-(T.card:D)):=by
 rw[jG,Lb p δ b R u];simp only[nY,q0];rw[M5 _ _ w,oc c T v]
def dM{x:Type*}[Y x](b:x->D):N (N x):=cP b (dn.image b)
def gP{x:Type*}[Y x](b:x->D)(p:Z):N (N x):=cP (λi=>b i%(p:D)) (dn.image λi=>b i%(p:D))
def d6{x:Type*}[Y x](b:x->D)(p:Z)(a:D):N (N x):=cP (λi=>b i%(p:D)) ((dn.image λi=>b i%(p:D)).erase (a%(p:D)))
lemma m8{v:Type*}[Y v](b:v->D)(p:Z)(a:D)(S:N v):S∈d6 b p a↔(fP S)/\(∀i∈S,∀j∈S,b i%(p:D)=b j%(p:D))/\∀i∈S,b i%(p:D)≠a%(p:D):=by
 rw[d6,n8];constructor
 ·rintro⟨z,r,t,y⟩
  exact⟨z,(λi x j u=>(y i x).trans (y j u).symm),λi x=>(y i x) ▸ (bz.mp t).1⟩
 ·rintro⟨z,y,w⟩
  rcases z with ⟨i,x⟩
  exact⟨⟨i,x⟩,b i%(p:D),bz.mpr ⟨w i x,FO _ (dC _)⟩,λj u=>y j u i x⟩
lemma q9{w:Type*}[Y w](b:w->D)(p:Z)(h:∀i j,b i%(p:D)=b j%(p:D)->b i=b j):gP b p=dM b:=by
 apply Į;intro S;constructor
 ·intro v
  rcases (dK (λi=>b i%(p:D)) S).mp v with ⟨u,x⟩
  exact(dK b S).mpr ⟨u,λi y j z=>h i j (x i y j z)⟩
 ·intro v
  rcases (dK b S).mp v with ⟨u,x⟩
  exact(dK (λi=>b i%(p:D)) S).mpr
   ⟨u,λi y j z=>jk (λa=>a%(p:D)) (x i y j z)⟩
lemma yQ{x:Type*}[Y x](b:x->D)(p:Z)(a:D) (h:∀i j,b i%(p:D)=b j%(p:D)->b i=b j)(y:∀i,b i%(p:D)≠a%(p:D)):d6 b p a=dM b:=by
 rw[d6]
 let v:a%(p:D)∉(dn.image λi=>b i%(p:D)):=by
  intro u;rcases d1.mp u with ⟨i,_,z⟩
  exact y i z
 rw[N.erase_eq_of_notMem v];exact q9 b p h
lemma oK{p:Z}(y:2<=p):1-(p:W)⁻¹≠0:=by
 let u:(2:O)<=p:=mod_cast y
 let z:1-(p:O)⁻¹≠0:=by have:=(Hs (by linarith:0<(p:O))).mpr (by linarith:1<(p:O));linarith
 let x:((1-(p:O)⁻¹:O):W)≠0:=mod_cast z
 simpa using x
lemma O7{z:Type*}[Y z](b:z->D){p:Z}(u:2<=p):jG p 0 (gP b p) (dM b) (λ_=>0) =(d5 (dn.image b) p:W):=by
 rw[gP,dM,s9 p 0 _ _ _ _ (λr y=>by rcases d1.mp y with ⟨i,_,x⟩;exact⟨i,x⟩) (λr y=>by rcases d1.mp y with ⟨i,_,x⟩;exact⟨i,x⟩) (oK u)]
 simp only[eH,uD,zpow_neg,Vu,d5,g7,FX,dr];push_cast;simp only[jq];ring
lemma Nj(H:N D)(p:Z)(a:D):g7 (Y6 a H) p=((H.image λb=>b%(p:D)).erase (a%(p:D))).card+1:=by
 unfold g7;rw[N.image_insert]
 let h:=N.card_erase_add_one (d4 (a%(p:D)) (H.image λb=>b%(p:D)))
 simpa[N.erase_insert_eq_erase] using h.symm
lemma QZ{u:Type*}[Y u](b:u->D)(a:D) (w:∀i,b i≠a){p:Z}(z:2<=p):jG p 1 (d6 b p a) (dM b) (λ_=>0) =(d5 (Y6 a (dn.image b)) p:W):=by
 let v:a∉dn.image b:=by simpa[d1,dC,Q5,not_exists] using w
 rw[d6,dM,s9 p 1 _ _ _ _ (λr y=>by
   rcases d1.mp (bz.mp y).2 with ⟨i,_,x⟩
   exact⟨i,x⟩)
  (λr y=>by rcases d1.mp y with ⟨i,_,x⟩;exact⟨i,x⟩)
  (oK z)]
 let c:(p:W)≠0:=mod_cast(by omega:p≠0)
 let e:(p:W)-1≠0:=by
  intro j;let t:(p:W)=1:=u8.mp j;have:p=1:=mod_cast t
  omega
 let Yr:=oK z;simp[eF,zpow_neg,Vu,d5,Nj,Vy v,FX,dr]
 push_cast;rw[qy];field_simp;ring
lemma jI{y:Type*}{f:y->W}(x:hf (λi=>‖f i-1‖)):Nc f:=by
 simpa[UA] using multipliable_one_add_of_summable x
lemma uY{z:Type*}{f:z->W} (x:hf (λi=>‖f i-1‖)):‖(∏' i,f i)-1‖<=eY (∑' i,‖f i-1‖)-1:=by
 let y:=jI x;apply le_of_tendsto ((y.hasProd.sub_const 1).norm)
 filter_upwards[] with S
 calc
  _<=eY (∑i∈S,‖f i-1‖)-1:=by simpa[UA] using N.norm_prod_one_add_sub_one_le S (λi=>f i-1)
  _<=_:=sub_le_sub_right (ed.mpr (x.sum_le_tsum S (λ_ _=>qa _))) 1
lemma zP{z:Type*}(S:N z){f:z->W} (x:hf (λi=>‖f i-1‖)):(∏' i,f i)=(∏i∈S,f i)*(∏' i:{i // i∉S},f i):=by
 let u:=jI (x.subtype (λi=>i∈S));let v:=jI (x.subtype (λi=>i∉S));let y:=u.tprod_mul_tprod_compl v;rw[N.tprod_subtype'] at y;exact y.symm
lemma zQ{y:Type*}(S:N y){f:y->W} (x:hf (λi=>‖f i-1‖)):‖(∏' i,f i)-(∏i∈S,f i)‖<= ‖∏i∈S,f i‖*(eY (∑' i:{i // i∉S},‖f i-1‖)-1):=by
 rw[zP S x,<-V4,qT]
 exact kw (uY (x.subtype (λi=>i∉S))) (qa _)
lemma Mj{x:Type*}(S:N x){f g:x->W} (b:hf (λi=>‖f i-1‖))(q:hf (λi=>‖g i-1‖)) (B e:x->O)(c:∀i∈S,1<=B i) (y:∀i∈S,‖f i‖<=B i)(z:∀i∈S,‖g i‖<=B i) (d:∀i∈S,‖f i-g i‖<=e i):‖(∏' i,f i)-(∏' i,g i)‖<=(∏i∈S,B i)*
  ((∑i∈S,e i)+(eY (∑' i:{i // i∉S},‖f i-1‖)-1)+(eY (∑' i:{i // i∉S},‖g i-1‖)-1)):=by
 let v:‖∏i∈S,f i‖<=∏i∈S,B i:=by rw[Bs];exact AX (λ_ _=>qa _) y
 let w:‖∏i∈S,g i‖<=∏i∈S,B i:=by rw[Bs];exact AX (λ_ _=>qa _) z
 let j:=zQ S b;let t:=zQ S q;let a:=q8 S f g B e c y z d;let r:0<=eY (∑' i:{i // i∉S},‖f i-1‖)-1:=uC.mpr (BB (Tp λ_=>qa _))
 let u:0<=eY (∑' i:{i // i∉S},‖g i-1‖)-1:=uC.mpr (BB (Tp λ_=>qa _))
 let l:=HL (∏' i,f i) (∏i∈S,f i) (∏' i,g i);let Vq:=HL (∏i∈S,f i) (∏i∈S,g i) (∏' i,g i);rw[qh (∏i∈S,g i)] at Vq
 calc
  _<=‖(∏' i,f i)-(∏i∈S,f i)‖+‖(∏i∈S,f i)-(∏i∈S,g i)‖+ ‖(∏' i,g i)-(∏i∈S,g i)‖:=by linarith
  _<=(∏i∈S,B i)*(eY (∑' i:{i // i∉S},‖f i-1‖)-1)+(∏i∈S,B i)*(∑i∈S,e i)+(∏i∈S,B i)*(eY (∑' i:{i // i∉S},‖g i-1‖)-1):=by
   exact jJ (jJ (j.trans (kx v r)) a) (t.trans (kx w u))
  _=_:=by ring
lemma Db{x:Type*}(S:N x)(n:x->Z) (w:dq n){y:Z}(j:0<y)(v:∀i∈S,y<n i):(∑i∈S,(1:O)/(n i:O)^2)<=1/(y:O):=by
 rw[<-dd (f:=λk:Z=>(1:O)/(k:O)^2) (λ_ _ _ _ h=>w h)];apply CY j;intro k u;rcases d1.mp u with ⟨i,z,rfl⟩
 exact v i z
lemma oY{x:Type*}(n:x->Z) (t:dq n){y:Z}(e:0<y)(j:∀i,y<n i) (f:x->O){K:O}(w:0<=K)(z:∀i,0<=f i) (v:∀i,f i<=K/(n i:O)^2):hf f/\(∑' i,f i)<=K/(y:O):=by
 have u (S:N x):(∑i∈S,f i)<=K/(y:O):=by
  calc
   _<=∑i∈S,K/(n i:O)^2:=df λi _=>v i
   _=K*(∑i∈S,(1:O)/(n i:O)^2):=by rw[dE];simp[jq]
   _<=K*(1/(y:O)):=kw (Db S n t e (λi _=>j i)) w
   _=_:=by ring
 exact⟨Te z u,O.tsum_le_of_sum_le z u⟩
section O8
open scoped FourierTransform SchwartzMap
variable {V:Type*}[hS V][hJ O V]
 [hI O V] [hO V] [h8 V]
def Jw:V≃L[O] V:=Units.mk0 ((2*np)⁻¹) (WG (by positivity)) • ContinuousLinearEquiv.refl O V
omit [hI O V] [hO V] [h8 V] in
@[simp] lemma xG (u:V):Jw u=(2*np)⁻¹ • u:=rfl
def je(x:Zu V W):Zu V W:=(((2*np)^ns O V)⁻¹:O) •
  Zu.compCLMOfContinuousLinearEquiv W Jw (𝓕⁻ x)
lemma Ml(x:Zu V W)(v:V):(∫u:V,je x u*bG (-QS*(ka O u v:W)))=x v:=by
 let A:O:=2*np;have z:0<A:=by dsimp[A];positivity
 let f:=λu:V=>(𝓕⁻ x) u*bG (-QS*((A*ka O u v:O):W))
 have TQ:(∫u:V,f (A⁻¹ • u))=A^ns O V • ∫u:V,f u:=by simpa only[WN,WF] using Measure.integral_comp_smul_of_nonneg z2 f A⁻¹ (hR:=(kc.mpr z).le)
 have y:(∫u:V,f u)=x v:=by
  have w:=jk (λH:Zu V W=>H v) (FourierTransform.fourier_fourierInv_eq (F:=Zu V W) x)
  rw[Zu.fourier_coe,O.fourier_eq'] at w;convert w using 1;apply du
  filter_upwards[] with u
  dsimp only[f,A];rw[u2,kt];congr 2;push_cast;ring_nf
 calc
  _=∫u:V,(A^ns O V)⁻¹ • f (A⁻¹ • u):=by
   apply du
   filter_upwards[] with u
   simp only[je,Ap,ph,Aq,xG]
   dsimp only[f,A];rw[HY];have j:2*np*((2*np)⁻¹*ka O u v)=ka O u v:=by field_simp
   rw[j];simp only[be,ks]
  _=(A^ns O V)⁻¹ • ∫u:V,f (A⁻¹ • u):=integral_smul _ _
  _=(A^ns O V)⁻¹ • (A^ns O V • x v):=by rw[TQ,y]
  _=x v:=by rw[smul_smul,inv_mul_cancel₀ (qs _ z.ne'),one_smul]
def qK(x:V→L[O] O)(F:V->W) (z:Zc F)(y:G O ∞ F):Zu V W:=(show Zc (λv=>bG (x v:W)*F v) from z.mul_left).toSchwartzMap (((bN.contDiff.comp x.contDiff).cexp).mul y)
omit [hI O V] [hO V] [h8 V] in
@[simp] lemma BG (ℓ:V→L[O] O) (F:V->W) (hF:Zc F) (Zd:G O ∞ F) (v:V):qK ℓ F hF Zd v=bG (ℓ v:W)*F v:=rfl
def bU(x:V→L[O] O)(F:V->W) (z:Zc F)(y:G O ∞ F):Zu V W:=je (qK x F z y)
lemma qv(x:V→L[O] O)(F:V->W) (z:Zc F)(y:G O ∞ F)(v:V):(∫u:V,bU x F z y u*bG (-(x v:W)-QS*(ka O u v:W)))=F v:=by
 calc
  _=bG (-(x v:W))*∫u:V,bU x F z y u*bG (-QS*(ka O u v:W)):=by
   rw[<-dv];apply du
   filter_upwards[] with u
   rw[u5,bH];ring_nf
  _=bG (-(x v:W))*(bG (x v:W)*F v):=by rw[bU,Ml,BG]
  _=F v:=by rw[<-ks,<-bH];simp
end O8
def g8(y:Z):N zq:=(XJ y).subtype ZA
@[simp] lemma o8 (y:Z) (p:zq):p∈g8 y↔(p:Z)<=y:=by
 exact(U8 (p:=ZA) (s:=XJ y) (a:=p)).trans (by rw[B3];exact and_iff_left p.property)
def g5{x:Type*}(δ:Z)(A:Z->N (N x)) (B:N (N x))(z:x->W):W:= ∏' p:zq,jG p δ (A p) B z
def dS(m:Z):O:=(1+m)*(4*(m:O)^2*2^m+2*m)+2*m+2*(m:O)^2
lemma kd(m:Z):0<=dS m:=by unfold dS;positivity
lemma n9{u:Type*}{δ:Z}(x:δ<=1) (A:Z->N (N u))(B:N (N u)) (z:u->W)(e:∀i,0<=(z i).re){y:Z}(t:0<y) (v:∀p:zq,y<(p:Z)->A p=B):hf (λp:zq=>‖jG p δ (A p) B z-1‖):=by
 apply(g8 y).summable_compl_iff.mp
 apply(oY (λp:{p:zq // p∉g8 y}=>(p.val:Z)) (λ_ _ w=>po (po w)) t (λp=>by have:=p.property;simp[o8,Kv] at this;exact this) (λp=>‖jG p.val δ (A p.val) B z-1‖) (kd B.card) (λ_=>qa _) ?_).1
 intro p;let j:y<(p.val:Z):=by have:=p.property;simpa[o8,Kv] using this
 rw[v p.val j];exact Da p.val.property.two_le x B z (λ_ _ i _=>e i)
lemma Dd{u:Type*}{δ:Z}(x:δ<=1) (A:Z->N (N u))(B:N (N u)) (z:u->W)(e:∀i,0<=(z i).re){y:Z}(t:0<y) (v:∀p:zq,y<(p:Z)->A p=B):(∑' p:{p:zq // p∉g8 y},‖jG p.val δ (A p.val) B z-1‖)<=dS B.card/(y:O):=by
 apply(oY (λp:{p:zq // p∉g8 y}=>(p.val:Z)) (λ_ _ w=>po (po w)) t (λp=>by have:=p.property;simp[o8,Kv] at this;exact this) (λp=>‖jG p.val δ (A p.val) B z-1‖) (kd B.card) (λ_=>qa _) ?_).2
 intro p;let j:y<(p.val:Z):=by have:=p.property;simpa[o8,Kv] using this
 rw[v p.val j];exact Da p.val.property.two_le x B z (λ_ _ i _=>e i)
def c7(y:Z):O:=∑p∈g8 y,(p:O)⁻¹
lemma Nk{j:Type*}[Y j]{δ:Z}(u:δ<=1) (A:Z->N (N j))(B:N (N j)) (z:j->W)(r:∀i,0<=(z i).re){y R:Z}(hy:2<=y) (g:∀p:zq,(A p).card<=R)(q:B.card<=R) (t:∀p:zq,y<(p:Z)->A p=B):
 ‖g5 δ A B z-g5 δ A B (λ_=>0)‖<=eY (4*R*c7 y)*(eY (2*R)*6*R*P y*(∑i,‖z i‖)*c7 y+2*(eY (dS B.card/(y:O))-1)):=by
 let x:O:=∑i,‖z i‖;let hZ:0<=x:=dj λ_ _=>qa _;let v:0<y:=by omega
 let Y4:(0:O)<y:=mod_cast v
 let W1:0<=P (y:O):=ej (mod_cast(by omega:1<=y));let E:=n9 u A B z r v t;let K:=n9 u A B (λ_=>0) (by simp) v t
 let b:zq->O:=λp=>eY (4*R*(p:O)⁻¹);let e:zq->O:=λp=>eY (2*R)*6*R*P y*x*(p:O)⁻¹;have Q (p:zq):1<=b p:=BB (by positivity)
 have c (w:j->W) (M:∀i,0<=(w i).re) (p:zq):‖jG p δ (A p) B w‖<=b p:=by
  apply(Om p.property.two_le u (A p) B w M).trans;apply ed.mpr;let l:((A p).card:O)<=R:=mod_cast g p
  let H:(B.card:O)<=R:=mod_cast q
  let d:0<=(p:O)⁻¹:=by positivity
  nlinarith
 have F (p:zq) (T:p∈g8 y):‖jG p δ (A p) B z-jG p δ (A p) B (λ_=>0)‖<=e p:=by
  let l:((A p).card:O)<=R:=mod_cast g p
  let H:(B.card:O)<=R:=mod_cast q
  let d:(0:O)<p:=mod_cast p.property.pos
  let Mu:0<=P (p:O):=ej (mod_cast p.property.one_le)
  let Mx:P (p:O)<=P (y:O):=eh d (mod_cast(o8 y p).mp T);let S:(p:O)⁻¹<=1/2:=oF p.property.two_le
  let Ms:2*((A p).card+B.card)*(p:O)⁻¹<=2*R:=by nlinarith[kz (by positivity:(0:O)<=R) (uC.mpr S),kz (show 0<=(p:O)⁻¹ by positivity) (show(0:O)<=2*R-((A p).card+B.card) by linarith)]
  let Mq:(2*(A p).card+4*B.card:O)<=6*R:=by linarith
  calc
   _<=eY (2*((A p).card+B.card)*(p:O)⁻¹)*((2*(A p).card+4*B.card)*(p:O)⁻¹*P p*x):=Mh p.property.two_le u (A p) B z r
   _<=eY (2*R)*((6*R)*(p:O)⁻¹*P y*x):=by gcongr
   _=e p:=by dsimp[e];ring
 let a:=Mj (g8 y) E K b e (λp _=>Q p) (λp _=>c z r p) (λp _=>c (λ_=>0) (by simp) p) F
 let Wq:(∏p∈g8 y,b p)=eY (4*R*c7 y):=by dsimp[b,c7];rw[<- zw,dE]
 let W0:(∑p∈g8 y,e p)=eY (2*R)*6*R*P y*x*c7 y:=by simp[e,c7,dE]
 let U:=Dd u A B z r v t;let MH:=Dd u A B (λ_=>0) (by simp) v t;rw[Wq,W0] at a
 calc
  _<=eY (4*R*c7 y)*(eY (2*R)*6*R*P y*x*c7 y+(eY (dS B.card/(y:O))-1)+(eY (dS B.card/(y:O))-1)):=by
   apply a.trans;gcongr
  _=_:=by dsimp[x];ring
lemma qO{a b:D}{x p:Z} (v:a.natAbs<=x)(w:b.natAbs<=x)(j:2*x<p)(z:a%(p:D)=b%(p:D)):a=b:=by
 let u:(p:D)∣a-b:=KP (KE.mp z)
 let UN:p∣(a-b).natAbs:=by simpa[Dy] using KU.mpr u
 let y:(a-b).natAbs<p:=by have:=đ a b;omega
 exact u8.mp (ĉ.mp (VW UN y))
lemma Dh{z:Type*}[Y z](b:z->D){x p:Z}(y:∀i,(b i).natAbs<=x)(v:2*x<p):gP b p=dM b:=q9 b p (λi j u=>qO (y i) (y j) v u)
lemma v9{v:Type*}[Y v](b:v->D) (a:D)(w:∀i,b i≠a){x p:Z}(y:∀i,(b i).natAbs<=x) (UO:a.natAbs<=x)(u:2*x<p):d6 b p a=dM b:=yQ b p a (λi j z=>qO (y i) (y j) u z) (λi z=>w i (qO (y i) UO u z))
lemma oL{x:Type*}[Y x](S:N (N x)):S.card<=2^dp x:=by
 simpa[Y.card_finset] using U0 S
lemma r8(H:N D):Yv (λp:zq=>(d5 H p:W)) (g9 H:W):=by
 exact(F9 H).hasProd.map Complex.ofRealHom.toMonoidHom
  bB
lemma J4{x:Type*}[Y x](b:x->D):g5 0 (gP b) (dM b) (λ_=>0) =(g9 (dn.image b):W):=by
 rw[g5];exact((r8 _).congr_fun λp=>O7 b p.property.two_le).tprod_eq
lemma Mr{x:Type*}[Y x](b:x->D)(a:D) (y:∀i,b i≠a):g5 1 (λp=>d6 b p a) (dM b) (λ_=>0) =(g9 (Y6 a (dn.image b)):W):=by
 rw[g5];exact((r8 _).congr_fun λp=>QZ b a y p.property.two_le).tprod_eq
lemma Q7{y:Type*}{p:Z}(u:0<p) (z:y->W)(S:N y):(p:W)^(-(1+∑i∈S,z i))=(p:W)⁻¹*bY p z S:=by
 let x:(p:W)≠0:=mod_cast u.ne'
 rw[nX x,<-KW]
 rw[show(P p:W)*(-(1+∑i∈S,z i))= -(P p:W)+(-(P p:W)*(∑i∈S,z i)) by ring,bH,ng,KW,nh x]
 simp[bY,KW]
def lW{x:Type*}(B:N (N x))(z:x->W):W:=∏S∈B,u1 (1+∑i∈S,z i)^((-1:D)^S.card)
lemma Lc{v:Type*}(B:N (N v))(z:v->W) (j:∀S∈B,(fP S))(c:∀i,0<(z i).re):Yv (λp:zq=>∏S∈B,(1-(p:W)⁻¹*bY p z S)^(-((-1:D)^S.card)))
  (lW B z):=by
 apply hasProd_prod;intro S t;have u:1<(1+∑i∈S,z i).re:=by simp only[bA,nj,zd];exact WW _ (N.sum_pos (λi _=>c i) (j S t))
 have y:=riemannZeta_eulerProduct_hasProd u
 have x (p:zq):(p:W)^(-(1+∑i∈S,z i)) =(p:W)⁻¹*bY p z S:=Q7 p.property.pos z S
 rcases qJ S.card with r | e
 ·simpa only[r,Bu,Df,x] using y
 ·have w:=y.inv₀ (riemannZeta_ne_zero_of_one_lt_re u)
  simpa only[e,FG,Df,Bu,WF,x] using w
lemma J6{y:Type*}{p:Z}(j:2<=p) (z:y->W)(S:N y)(w:∀i∈S,0<=(z i).re):1-(p:W)⁻¹*bY p z S≠0:=by
 let u:(1:O)<p:=mod_cast(by omega:1<p)
 let x:=(kM (by omega) z S w).trans_lt ((Hs (by positivity:(0:O)<p)).mpr u)
 intro v;rw[<-u8.mp v,qb] at x;exact x.false
lemma O9{x:Type*}{p:Z}(u:2<=p)(δ:Z) (A B:N (N x))(z:x->W)(v:∀i,0<=(z i).re):kB p δ A z=jG p δ A B z*∏S∈B,(1-(p:W)⁻¹*bY p z S)^(-((-1:D)^S.card)):=by
 rw[jG,ks,<-AT]
 let y:(∏S∈B,(1-(p:W)⁻¹*bY p z S)^((-1:D)^S.card) *(1-(p:W)⁻¹*bY p z S)^(-((-1:D)^S.card)))=1:=by
  apply N.prod_eq_one;intro S _;rw[<-Vs (J6 u z S (λi _=>v i)),add_neg_cancel,zpow_zero]
 rw[y,q0]
lemma SY{x:Type*}(δ:Z) (A:Z->N (N x))(B:N (N x))(z:x->W) (u:∀S∈B,(fP S))(y:∀i,0<(z i).re){H:W} (v:Yv (λp:zq=>jG p δ (A p) B z) H):Yv (λp:zq=>kB p δ (A p) z) (H*lW B z):=by
 exact(v.mul (Lc B z u y)).congr_fun λp=>O9 p.property.two_le δ (A p) B z (λi=>(y i).le)
abbrev fq{κ:Type*}(A:κ->Type*):=Σ x:N κ,(p:x)->A p
def jv{κ:Type*}{A:κ->Type*} (w:(p:κ)->A p->W)(c:fq A):W:= ∏p:c.1,w p (c.2 p)
def jw{κ:Type*}[QF κ]{A:κ->Type*}[∀p,Y (A p)](w:(p:κ)->A p->W)(p:κ):O:=∑a,‖w p a‖
lemma kH{κ:Type*}[QF κ]{A:κ->Type*}[∀p,Y (A p)](w:(p:κ)->A p->W)(p:κ):0<=jw w p:=dj λ_ _=>qa _
lemma Dj{κ:Type*}[QF κ]{A:κ->Type*}[∀p,Y (A p)](w:(p:κ)->A p->W)(x:N κ):(∑c:(p:x)->A p,‖jv w ⟨x,c⟩‖)=∏p∈x,jw w p:=by
 simp only[jv,Bs,jw];rw[<-Ub (λ(p:x) (a:A p)=>‖w p a‖)];exact FS x (λp=>∑a,‖w p a‖)
lemma Sz{κ:Type*}[QF κ]{A:κ->Type*}[∀p,Y (A p)](w:(p:κ)->A p->W)(x:N κ):(∑c:(p:x)->A p,jv w ⟨x,c⟩)=∏p∈x,∑a,w p a:=by
 simp only[jv];rw[<-Ub (λ(p:x) (a:A p)=>w p a)];exact FS x (λp=>∑a,w p a)
lemma oM{κ:Type*}[QF κ]{A:κ->Type*}[∀p,Y (A p)](w:(p:κ)->A p->W)(x:hf (jw w)):hf (λc:fq A=>‖jv w c‖):=by
 apply(summable_sigma_of_nonneg (λ_=>qa _)).mpr;refine⟨λ_=>(hasSum_fintype _).summable,?_⟩;simp_rw[Tn,Dj];exact Td (kH w) x
lemma Pd{κ:Type*}[QF κ]{A:κ->Type*}[∀p,Y (A p)](w:(p:κ)->A p->W)(z:hf (jw w)):Yv (λp=>1+∑a,w p a) (∑' c:fq A,jv w c):=by
 let y:=(oM w z).of_norm;apply hasProd_one_add_of_hasSum_prod
 exact y.hasSum.sigma λx=>by
  simpa[Sz] using
   hasSum_fintype (λc:(p:x)->A p=>jv w ⟨x,c⟩)
end
section
lemma Ka{κ:Type*}[QF κ]{A:κ->Type*}[∀p,Y (A p)](w:(p:κ)->A p->W)(y:hf (jw w)):(∑' c:fq A,‖jv w c‖)<=eY (∑' p,jw w p):=by
 let z:=oM w y;rw[z.tsum_sigma];simp_rw[Tn,Dj];let x:=Td (kH w) y;apply x.tsum_le_of_sum_le;intro T
 calc
  _<=∑s∈(T.biUnion id).powerset,∏p∈s,jw w p:=dg (λs x=>KI.mpr (N.subset_biUnion_of_mem id x)) (λs _ _=>dF λ_ _=>kH w _)
  _=∏p∈T.biUnion id,(1+jw w p):=(N.prod_one_add _).symm
  _<=eY (∑p∈T.biUnion id,jw w p):=O.prod_one_add_le_exp_sum _ (kH w)
  _<=_:=ed.mpr (y.sum_le_tsum _ λp _=>kH w p)
lemma Ja{w:Type*}{p:Z}(c:1<=p) (z:w->W)(S:N w)(e:(fP S)){x:O}(y:0<=x) (v:∀i∈S,x<=(z i).re):‖bY p z S‖<=(p:O)^(-x):=by
 have t:(0:O)<p:=by exact_mod_cast(by omega:0<p)
 have d:0<=P (p:O):=ej (by exact_mod_cast c);obtain⟨i,u⟩:=e
 have g:x<=∑j∈S,(z j).re:=(v i u).trans (KH (λj r=>y.trans (v j r)) u)
 rw[bY,bK,er t];apply ed.mpr;simp only[bI,bJ,bX,Ug,bP,Va,uL,uD,zd];nlinarith
def oG{x:Type*}(δ:Z)(z:x->W) (p:zq)(S:N x):W:=((p:W)-δ)⁻¹*((-1:W)^S.card*bY p z S)
lemma EU{j:Type*}{δ:Z}(y:δ<=1) (z:j->W)(p:zq)(S:N j)(e:(fP S)){x:O}(u:0<=x)(r:∀i∈S,x<=(z i).re):‖oG δ z p S‖<=2/(p:O)^(1+x):=by
 let w:=v8 p.property.two_le y;let t:‖(p:W)-δ‖=(p:O)-δ:=by let h:=nb w.1.le;simpa using h
 let v:(0:O)<p:=mod_cast p.property.pos
 calc
  _=((p:O)-δ)⁻¹*‖bY p z S‖:=by simp[oG,qT,Bo,t,qe,qY,qb,qp,qn]
  _<=(2*(p:O)⁻¹)*(p:O)^(-x):=kv w.2.1 (Ja p.property.one_le z S e u r) (qa _) (by positivity)
  _=_:=by rw[eu v.le,ep v,ew];field_simp
lemma EW{s:O}(x:1<s):(∑' p:zq,1/(p:O)^s)<=P (u1 (s:W)).re:=by
 let z:hf (λn:Z=>b6 n/((n:O)^s*P n)):=(EG.mpr x).of_nonneg_of_le (l8 s) (C9 s)
 let y:=(EG.mpr x).comp_injective (λp q:zq=>po)
 have u (p:zq):b6 (p:Z)/((p:O)^s*P (p:O))=1/(p:O)^s:=by
  let v:P (p:O)≠0:=(ek (mod_cast p.property.one_lt)).ne';rw[KC p.property];field_simp
 rw[HD x]
 apply y.tsum_le_tsum_of_inj (λp:zq=>(p:Z)) (λ_ _=>po) (λn _=>l8 s n) (λp=>(u p).symm.le) z
def ko{x:Type*}(δ:Z)(A:Z->N (N x)) (z:x->W)(p:zq)(S:{S // S∈A p}):W:=oG δ z p S
lemma tj{w:Type*}{δ R:Z}(y:δ<=1) (A:Z->N (N w))(z:w->W){x:O}(u:0<=x) (j:∀p:zq,∀S∈A p,(fP S)) (t:∀p:zq,(A p).card<=R)(c:∀i,x<=(z i).re)(p:zq):jw (ko δ A z) p<=(2*R)/(p:O)^(1+x):=by
 let e:∀S:{S // S∈A p},‖ko δ A z p S‖<=2/(p:O)^(1+x):=λS=>EU y z p S (j p S S.property) u (λ_ _=>c _)
 let v:=df (s:=dn) (λS _=>e S);let r:((A p).card:O)<=R:=mod_cast t p
 simp[dX,qj,bo,Y.card_coe] at v
 exact v.trans (by calc
  _<=(R:O)*(2/(p:O)^(1+x)):=kx r (by positivity)
  _=_:=by ring)
lemma lX{v:Type*}{δ R:Z}(y:δ<=1) (A:Z->N (N v))(z:v->W){x:O}(u:0<x) (j:∀p:zq,∀S∈A p,(fP S)) (t:∀p:zq,(A p).card<=R)(r:∀i,x<=(z i).re):hf (jw (ko δ A z)):=by
 have e:=(EG.mpr (by linarith:1<1+x)).comp_injective (λp q:zq=>po)
 have w:hf (λp:zq=>(2*R)/(p:O)^(1+x)):=by simpa only[dr,q1] using e.mul_left (2*R:O)
 exact w.of_nonneg_of_le (kH _) (tj y A z
  u.le j t r)
lemma Kd{v:Type*}{δ R:Z}(x:δ<=1) (A:Z->N (N v))(z:v->W){u:O}(y:0<u) (w:∀p:zq,∀S∈A p,(fP S)) (j:∀p:zq,(A p).card<=R)(t:∀i,u<=(z i).re):Yv (λp:zq=>kB p δ (A p) z)
  (∑' c:fq (λp:zq=>{S // S∈A p}),jv (ko δ A z) c):=by
 apply(Pd _ (lX x A z y w j t)).congr_fun;intro p;simp only[kB,ko,oG,<-dE,]
 congr 2;exact(Tu (A p) (λS=>(-1:W)^S.card*bY p z S)).symm
lemma Dk{e:Type*}{δ R:Z}(y:δ<=1) (A:Z->N (N e))(z:e->W){x:O}(u:0<x) (w:∀p:zq,∀S∈A p,(fP S)) (j:∀p:zq,(A p).card<=R)(t:∀i,x<=(z i).re):
 (∑' c:fq (λp:zq=>{S // S∈A p}),‖jv (ko δ A z) c‖)<=eY ((2*R)*P (u1 ((1+x:O):W)).re):=by
 have v:=lX y A z u w j t;refine(Ka _ v).trans (ed.mpr ?_)
 have d:=(EG.mpr (by linarith:1<1+x)).comp_injective (λp q:zq=>po)
 have r:hf (λp:zq=>(2*R)/(p:O)^(1+x)):=by simpa only[dr,q1] using d.mul_left (2*R:O)
 calc
  _<=∑' p:zq,(2*R)/(p:O)^(1+x):=v.tsum_le_tsum (tj y A z u.le w j t) r
  _=(2*R:O)*(∑' p:zq,1/(p:O)^(1+x)):=by simp only[<-uH,q1]
  _<=_:=kw (EW (by linarith)) (by positivity)
def gI{x:Type*}{A:Z->N (N x)}(c:fq (λp:zq=>{S // S∈A p}))(p:zq):N x:=by
 exact if y:p∈c.1 then (c.2 ⟨p,y⟩).val else ∅
@[simp] lemma jT {ι:Type*} {A:Z->N (N ι)} (c:fq (λp:zq=>{S // S∈A p})) {p:zq} (hp:p∈c.1):gI c p=(c.2 ⟨p,hp⟩).val:=by simp[gI,hp]
@[simp] lemma qw {ι:Type*} {A:Z->N (N ι)} (c:fq (λp:zq=>{S // S∈A p})) {p:zq} (hp:p∉c.1):gI c p = ∅:=by simp[gI,hp]
def gC{x:Type*}{A:Z->N (N x)}(c:fq (λp:zq=>{S // S∈A p}))(i:x):Z:=by
 exact ∏p∈c.1.filter (λp=>i∈gI c p),(p:Z)
lemma oN{x:Type*}{A:Z->N (N x)} (c:fq (λp:zq=>{S // S∈A p}))(i:x):Zr (gC c i):=by
 apply N.squarefree_prod_of_pairwise_isCoprime
 ·intro p _ q _ y
  exact Nat.coprime_iff_isRelPrime.mp ((Ua p.property q.property).mpr (λz=>y (po z)))
 ·intro p _
  exact p.property.prime.squarefree
lemma wc{y:Type*}{A:Z->N (N y)} (c:fq (λp:zq=>{S // S∈A p}))(p:zq)(i:y):(p:Z)∣gC c i↔i∈gI c p:=by
 rw[gC,p.property.prime.dvd_finsetProd_iff];constructor
 ·rintro⟨q,j,z⟩
  let u:p=q:=po ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp z);simpa[u] using(d0.mp j).2
 ·intro x
  let w:p∈c.1:=by by_contra v;simp[qw c v] at x
  exact⟨p,d0.mpr ⟨w,x⟩,dvd_refl _⟩
def jE{x:Type*}[Y x](d:x->Z):N zq:=by
 exact(dn.biUnion λi=>(d i).primeFactors).subtype ZA
lemma BH{y:Type*}[Y y]{d:y->Z}(z:∀i,d i≠0)(p:zq):p∈jE d↔∃i,(p:Z)∣d i:=by
 refine(U8 (a:=(⟨p.val,p.property⟩:{n:Z // ZA n}))).trans ?_;simp[FN,dC,Q5,AV,p.property,Q5]
 constructor
 ·rintro⟨i,x,_⟩
  exact⟨i,x⟩
 ·rintro⟨i,x⟩
  exact⟨i,x,z i⟩
def dO{x:Type*}[Y x](d:x->Z)(p:zq):N x:=by
 exact dn.filter λi=>(p:Z)∣d i
@[simp] lemma Pe {ι:Type*} [Y ι]
 (d:ι->Z) (p:zq) (i:ι):i∈dO d p↔(p:Z)∣d i:=by
 simp[dO]
lemma m4{x:Type*}[Y x](d:x->Z) (y:∀i,d i≠0)(p:zq):(dO d p).Nonempty↔p∈jE d:=by
 rw[BH y];simp[N.Nonempty]
lemma EY{y:Type*}{A:Z->N (N y)} (c:fq (λp:zq=>{S // S∈A p}))(p:zq)(h:(gI c p).Nonempty):gI c p∈A p:=by
 by_cases x:p∈c.1
 ·rw[jT c x]
  exact(c.2 ⟨p,x⟩).property
 ·simp[qw c x] at h
lemma wA{x:Type*}[Y x]{A:Z->N (N x)} (c:fq (λp:zq=>{S // S∈A p}))(p:zq):dO (gC c) p=gI c p:=by
 ext i;simp[wc]
lemma Qw{y:Type*}[Y y]{A:Z->N (N y)} (z:∀p:zq,∀S∈A p,(fP S)) (c:fq (λp:zq=>{S // S∈A p})):jE (gC c)=c.1:=by
 ext p;rw[<-m4 _ (λi=>(oN c i).ne_zero),wA]
 by_cases x:p∈c.1
 ·simp[x,Kl,jT c x]
  exact z p _ (c.2 ⟨p,x⟩).property
 ·simp[x]
lemma RV{j:Type*}{A:Z->N (N j)} (z:∀p:zq,∀S∈A p,(fP S)){c e:fq (λp:zq=>{S // S∈A p})}(h:∀p,gI c p=gI e p):c=e:=by
 have v (p:zq):p∈c.1↔(gI c p).Nonempty:=by
  by_cases x:p∈c.1
  ·simp only[x,true_iff,jT c x]
   exact z p _ (c.2 ⟨p,x⟩).property
  ·simp[x]
 have w (p:zq):p∈e.1↔(gI e p).Nonempty:=by
  by_cases x:p∈e.1
  ·simp only[x,true_iff,jT e x]
   exact z p _ (e.2 ⟨p,x⟩).property
  ·simp[x]
 have u:c.1=e.1:=Į λp=>by rw[v,w,h]
 rcases c with ⟨y,c⟩
 rcases e with ⟨Q,e⟩
 dsimp only at u;subst Q;congr 1;funext p;apply po;simpa only[jT ⟨y,c⟩ p.property,jT ⟨y,e⟩ p.property] using h p
def cZ{x:Type*}[Y x](A:Z->N (N x)):={d:x->Z // (∀i,Zr (d i))/\∀p:zq,(dO d p).Nonempty->dO d p∈A p}
def ro{x:Type*}[Y x]{A:Z->N (N x)} (d:cZ A):fq (λp:zq=>{S // S∈A p}):= ⟨jE d.val,λp=>⟨dO d.val p,d.property.2 p ((m4 d.val (λi=>(d.property.1 i).ne_zero) p).mpr p.property)⟩⟩
lemma Eo{y:Type*}[Y y]{A:Z->N (N y)} (d:cZ A)(p:zq):gI (ro d) p=dO d.val p:=by
 by_cases x:p∈jE d.val
 ·exact jT (ro d) x
 ·rw[qw (ro d) x]
  apply Eq.symm
  exact N.not_nonempty_iff_eq_empty.mp (λh=>x ((m4 d.val (λi=>(d.property.1 i).ne_zero) p).mp h))
lemma Gm{y:Type*}[Y y]{A:Z->N (N y)}(d:cZ A):gC (ro d)=d.val:=by
 funext i;apply(Nat.Squarefree.ext_iff (oN _ i) (d.property.1 i)).mpr;intro p z;let x:zq:=⟨p,z⟩
 exact(wc (ro d) x i).trans ((Iff.of_eq (jk (λS:N y=>i∈S) (Eo d x))).trans (Pe d.val x i))
def T8{x:Type*}[Y x]{A:Z->N (N x)} (c:fq (λp:zq=>{S // S∈A p})):cZ A:= ⟨gC c,oN c,λp h=>by rw[wA] at h ⊢;exact EY c p h⟩
def qP{x:Type*}[Y x](A:Z->N (N x))(y:∀p:zq,∀S∈A p,(fP S)):fq (λp:zq=>{S // S∈A p})≃cZ A where
 toFun:=T8
 invFun:=ro
 left_inv c:=by apply RV y;intro p;rw[Eo];exact wA c p
 right_inv d:=po (Gm d)
lemma Gp{x:Type*}[Y x]{A:Z->N (N x)}{M:Type*}[CommMonoid M](c:fq (λp:zq=>{S // S∈A p}))(f:zq->x->M):(∏i,∏p∈c.1.filter (λp=>i∈gI c p),f p i)=∏p∈c.1,∏i∈gI c p,f p i:=by
 simp_rw[U5];rw[N.prod_comm];apply zk rfl;intro p _;rw[<-U5];congr 1;ext i;simp
lemma Nl{x:Type*}{A:Z->N (N x)} (c:fq (λp:zq=>{S // S∈A p}))(i:x):b2 (gC c i)=∏_p∈c.1.filter (λp=>i∈gI c p),(-1:D):=by
 unfold gC
 rw[TA (λp:zq=>(p:Z))
  Ĝ _ (λp _ q _ y=>(Ua p.property q.property).mpr (λh=>y (po h)))]
 apply zk rfl;intro p _;exact ě p.property
lemma Gq{x:Type*}[Y x]{A:Z->N (N x)} (c:fq (λp:zq=>{S // S∈A p})):(∏i,b2 (gC c i))=∏p∈c.1,(-1:D)^(gI c p).card:=by
 simp_rw[Nl];rw[Gp c (λ_ _=>(-1:D))];simp[ET]
lemma Q8{x:Type*}{A:Z->N (N x)} (c:fq (λp:zq=>{S // S∈A p}))(i:x):P (gC c i)=∑p∈c.1.filter (λp=>i∈gI c p),P (p:Z):=by
 rw[gC,BD];exact Ħ (λp _=>mod_cast p.property.ne_zero)
lemma Ld{x:Type*}(p:Z)(z:x->W)(S:N x):bY p z S=∏i∈S,bG (-(P p:W)*z i):=by
 rw[bY,dE,J1]
lemma Qy{x:Type*}[Y x]{A:Z->N (N x)} (c:fq (λp:zq=>{S // S∈A p}))(z:x->W):(∏p∈c.1,bY p z (gI c p))=bG (-∑i,(P (gC c i):W)*z i):=by
 simp_rw[Ld];rw[<-Gp c (λp i=>bG (-(P (p:Z):W)*z i)),<-FQ,J1]
 apply zk rfl;intro i _;rw[<-J1,Q8,bb];congr 1;simp[dh,<-FQ,neg_mul]
def iz{x:Type*}[Y x](δ:Z)(d:x->Z):W:=∏p∈jE d,((p:W)-δ)⁻¹
def aZ{x:Type*}[Y x](δ:Z) (d:x->Z)(z:x->W):W:=iz δ d*(∏i,(b2 (d i):W))*bG (-∑i,(P (d i):W)*z i)
lemma kO{x:Type*}[Y x]{A:Z->N (N x)}(u:∀p:zq,∀S∈A p,(fP S)) (δ:Z)(c:fq (λp:zq=>{S // S∈A p}))(z:x->W):jv (ko δ A z) c =aZ δ (gC c) z:=by
 let y:(∏i,(b2 (gC c i):W))=∏p∈c.1,(-1:W)^(gI c p).card:=by
  exact_mod_cast Gq c
 rw[aZ,iz,Qw u c,y,<-Qy c z,<-AT,<-AT]
 unfold jv ko oG;rw[<-FS c.1];apply zk rfl;intro p _;rw[<-jT c p.property];ring
lemma og{v:Type*}[Y v]{δ R:Z}(y:δ<=1) (A:Z->N (N v))(z:v->W){w:O}(u:0<w) (x:∀p:zq,∀S∈A p,(fP S)) (j:∀p:zq,(A p).card<=R)(t:∀i,w<=(z i).re):hf (λd:cZ A=>‖aZ δ d.val z‖):=by
 apply(qP A x).summable_iff.mp;change hf (λc=>‖aZ δ (gC c) z‖);simp_rw[<-kO x δ];exact oM _ (lX y A z u x j t)
lemma Ph{v:Type*}[Y v]{δ R:Z}(y:δ<=1) (A:Z->N (N v))(z:v->W){w:O}(u:0<w) (x:∀p:zq,∀S∈A p,(fP S)) (j:∀p:zq,(A p).card<=R)(t:∀i,w<=(z i).re):Yv (λp:zq=>kB p δ (A p) z)
  (∑' d:cZ A,aZ δ d.val z):=by
 rw[<-(qP A x).tsum_eq (λd=>aZ δ d.val z)]
 change Yv _ (∑' c,aZ δ (gC c) z);simp_rw[<-kO x δ];exact Kd y A z u x j t
lemma Kh{w:Type*}[Y w]{δ R:Z}(y:δ<=1) (A:Z->N (N w))(z:w->W){v:O}(u:0<v) (x:∀p:zq,∀S∈A p,(fP S)) (j:∀p:zq,(A p).card<=R)(t:∀i,v<=(z i).re):
 (∑' d:cZ A,‖aZ δ d.val z‖)<=eY ((2*R)*P (u1 ((1+v:O):W)).re):=by
 rw[<-(qP A x).tsum_eq (λd=>‖aZ δ d.val z‖)]
 change(∑' c,‖aZ δ (gC c) z‖)<=_;simp_rw[<-kO x δ];exact Dk y A z u x j t
lemma Nm{y:Type*}[Y y]{δ R:Z}(u:δ<=1) (A:Z->N (N y))(B:N (N y))(z:y->W){w:O}(x:0<w) (j:∀p:zq,∀S∈A p,(fP S)) (r:∀p:zq,(A p).card<=R)(v:∀i,w<=(z i).re) (t:∀S∈B,(fP S)){H:W}
 (e:Yv (λp:zq=>jG p δ (A p) B z) H):(∑' d:cZ A,aZ δ d.val z) =H*lW B z:=by
 exact(Ph u A z x j r v).unique (SY δ A B z t (λi=>x.trans_le (v i)) e)
lemma Pk{y:Type*}(s:N y)(d:y->Z){p:Z}(x:ZA p):p∣s.lcm d↔∃i∈s,p∣d i:=by
 induction s using br with
 | empty=>simp[x.not_dvd_one]
 | @insert i s z ih=>
  rw[Ą];change p∣Nat.lcm (d i) (s.lcm d)↔_;simp[x.dvd_lcm,ih,d2,exists_eq_or_imp]
lemma rD{y:Type*}[Y y]{d:y->Z} (x:∀i,d i≠0):jE d=(bD d).primeFactors.subtype ZA:=by
 ext p;change p∈jE d↔(⟨p.val,p.property⟩:{n:Z // ZA n})∈(bD d).primeFactors.subtype ZA
 rw[BH x p,U8,AV];have z:dn.lcm d≠0:=(kS (λi=>eS (x i))).ne'
 simp only[p.property,Q5,bD,Pk _ _ p.property,dC,Q5];exact⟨λh=>⟨h,z⟩,λh=>h.1⟩
lemma zR{y:Type*}[Y y]{d:y->Z}(x:∀i,Zr (d i)):bD d=∏p∈jE d,(p:Z):=by
 rw[rD (λi=>(x i).ne_zero)]
 change bD d=ĩ ((bD d).primeFactors.subtype ZA) (λp:{n:Z // ZA n}=>p.val)
 rw[VP (λp:Z=>p) (λp z=>EJ z)]
 exact(EF (qo x)).symm
lemma zS{y:Type*}[Y y]{d:y->Z} (x:∀i,Zr (d i)):(bD d).totient=∏p∈jE d,((p:Z)-1):=by
 rw[rD (λi=>(x i).ne_zero)]
 change(bD d).totient=ĩ ((bD d).primeFactors.subtype ZA) (λp:{n:Z // ZA n}=>p.val-1)
 rw[VP (λp:Z=>p-1) (λp z=>EJ z)]
 rw[VD,EF (qo x),İ (kS (λi=>eS (x i).ne_zero)),qn]
lemma Np{x:Type*}[Y x]{d:x->Z}(y:∀i,Zr (d i)):iz 0 d=(bD d:W)⁻¹:=by
 simp[iz,eH,uD,KN];rw[zR y,BD]
lemma Oo{x:Type*}[Y x]{d:x->Z}(y:∀i,Zr (d i)):iz 1 d=((bD d).totient:W)⁻¹:=by
 simp only[iz,eF,KN];rw[zS y,BD];congr 1;apply zk rfl;intro p _;simp only[J5 p.property.one_le,eF]
def aR(x:Type*)[Y x]:hG O x→L[O] O:=∑i,hG.proj i
@[simp] lemma oq {ι:Type*} [Y ι] (v:hG O ι):aR ι v=∑i,v i:=by simp[aR]
def jR{x:Type*}(L:O)(d:x->Z):hG O x:=n0 2 (λi=>P (d i)/L)
@[simp] lemma Nq {ι:Type*} (L:O) (d:ι->Z) (i:ι):jR L d i=P (d i)/L:=rfl
def f6{x:Type*}(L:O)(u:hG O x)(i:x):W:=(1+QS*(u i:W))/(L:W)
@[simp] lemma U6 {ι:Type*} (L:O) (u:hG O ι) (i:ι):(f6 L u i).re=L⁻¹:=by
 simp[f6,nc]
lemma vH{x:Type*}[Y x](δ:Z)(d:x->Z) (z w:x->W)(h:∀i,(z i).re=(w i).re):‖aZ δ d z‖=‖aZ δ d w‖:=by
 simp only[aZ,qT,bK,bJ,zd,bI,bX,bP,uL,uD,h]
lemma kZ{x:Type*}[Y x](δ:Z)(d:x->Z) (L:O)(u:hG O x):‖aZ δ d (f6 L u)‖=‖aZ δ d (λ_=>(L⁻¹:O))‖:=by
 apply vH;intro i;simp
lemma l5{x:Type*}[Y x](δ:Z)(d:x->Z)(L:O):h9 (λu:hG O x=>aZ δ d (f6 L u)):=by
 unfold aZ f6;fun_prop
lemma Ra{x:Type*}[Y x](L:O)(d:x->Z) (u:hG O x):(∑i,(P (d i):W)*f6 L u i) =(aR x (jR L d):W)+QS*(ka O u (jR L d):W):=by
 simp[oq,bb,Ac.inner_apply,O.inner_apply,Nq,dE,<-dP]
 apply dU rfl;intro i _;simp[f6,bQ,EP,jq];ring
lemma tq{x:Type*}[Y x](δ:Z)(d:x->Z)(L:O)(F:hG O x->W) (z:Zc F)(y:G O ∞ F):(∫u:hG O x,bU (aR x) F z y u *aZ δ d (f6 L u)) =iz δ d*(∏i,(b2 (d i):W)) *F (jR L d):=by
 simp only[aZ,Ra,neg_add_rev];rw[<-qv (aR x) F z y (jR L d),<-dv]
 apply du
 filter_upwards[] with u
 rw[u5];ring_nf
lemma rT{x:Type*}[Y x](δ:Z)(d:x->Z)(L:O)(Φ:Zu (hG O x) W):ds (λu=>Φ u*aZ δ d (f6 L u)):=by
 apply Φ.integrable.mul_bdd (l5 δ d L).aestronglyMeasurable
 filter_upwards[] with u
 exact(kZ δ d L u).le
def lG{x:Type*}[Y x](δ:Z) (A:Z->N (N x))(L:O)(F:hG O x->W):W:=∑' d:cZ A,iz δ d.val*(∏i,(b2 (d.val i):W)) *F (jR L d.val)
lemma r9{x:Type*}[Y x]{δ R:Z}(z:δ<=1) (A:Z->N (N x)){L:O}(r:0<L) (e:∀p:zq,∀S∈A p,(fP S)) (c:∀p:zq,(A p).card<=R) (F:hG O x->W)(w:Zc F)(v:G O ∞ F):lG δ A L F=∫u:hG O x,bU (aR x) F w v u *
   ∑' d:cZ A,aZ δ d.val (f6 L u):=by
 let:Countable (cZ A):=by unfold cZ;infer_instance
 let Φ:=bU (aR x) F w v
 let g:=og z A (λ_=>(L⁻¹:O)) (kc.mpr r)
  e c (λ_=>kk)
 have y (d:cZ A):ds (λu=>Φ u*aZ δ d.val (f6 L u)):=rT δ d.val L Φ
 let t:hf (λd:cZ A=>∫u:hG O x,‖Φ u*aZ δ d.val (f6 L u)‖):=by
  simp_rw[qT,kZ,integral_mul_const];exact g.mul_left _
 let j:=(hasSum_integral_of_summable_integral_norm y t).tsum_eq;simp[tq,Φ] at j;rw[lG,j];apply du
 filter_upwards[] with u
 exact uH
lemma pQ{t:Type*}[Y t](d b:t->Z):(∀p:zq,(dO d p).Nonempty->dO d p∈gP (λi=>(b i:D)) p)↔qE d b:=by
 constructor
 ·intro h p v _ i j y u
  let w:=h ⟨p,v⟩ ⟨i,by simp[dO,y]⟩;rw[gP,dK] at w;let z:=w.2 i (by simp[dO,y]) j (by simp[dO,u]);change b i % p=b j % p;exact_mod_cast z
 ·intro h p v
  rw[gP,dK];refine⟨v,?_⟩;intro i y j u;let x:p.val∣d i:=by simpa[dO] using y
  let e:p.val∣d j:=by simpa[dO] using u
  let r:p.val∣bD d:=x.trans (DH (dC i));let z:b i % p.val=b j % p.val:=h p.val p.property r i j x e;exact_mod_cast z
lemma tw{j:Type*}[Y j](d b:j->Z)(a:Z):(∀p:zq,(dO d p).Nonempty->dO d p∈d6 (λi=>(b i:D)) p a)↔Bn d b a:=by
 constructor
 ·intro h
  refine⟨?_,?_⟩
  ·apply(pQ d b).mp
   intro p y;let v:=(m8 _ _ _ _).mp (h p y);rw[gP,dK];exact⟨v.1,v.2.1⟩
  ·intro p y _ i u z
   let v:=(m8 _ _ _ _).mp (h ⟨p,y⟩ ⟨i,by simp[dO,u]⟩)
   apply v.2.2 i (by simp[dO,u]);change b i % p=a % p at z;exact_mod_cast z
 ·rintro⟨h,t⟩ p y
  rw[m8];let w:=(pQ d b).mpr h p y;rw[gP,dK] at w;refine⟨w.1,w.2,?_⟩;intro i u z;let x:p.val∣d i:=by simpa[dO] using u
  apply t p.val p.property (x.trans (DH (dC i))) i x;change b i % p.val=a % p.val;exact_mod_cast z
lemma A8{n:Z}(X:Z) (F:(o n->O)->O)(b:o n->Z):lG 0 (gP (λi=>(b i:D))) (P X) (λv=>(F (fQ v):W))=∑' d:o n->Z,((aV X F d*kA d b:O):W):=by
 let x:=λd:o n->Z=>(∀i,Zr (d i))/\∀p:zq,(dO d p).Nonempty->dO d p∈gP (λi=>(b i:D)) p
 change(∑' d:{d // x d},iz 0 d.val *(∏i,(b2 (d.val i):W)) *(F (jR (P X) d.val).ofLp:W))=_
 refine(Tq {d | x d} (λd=>iz 0 d *(∏i,(b2 (d i):W)) *(F (jR (P X) d).ofLp:W))).trans ?_
 apply tsum_congr;intro d;by_cases y:x d
 ·rw[Av (show d∈{d | x d} from y),Np y.1]
  let z:=(n7 y.1).mpr ((pQ d b).mp y.2);simp[aV,kA,kY z,bQ,N5,VU,EP,bS]
  change(bD d:W)⁻¹*(∏i,(b2 (d i):W)) *(F (e6 X d):W)=_
  ring
 ·rw[At (show d∉{d | x d} from y)]
  let u:aV X F d*kA d b=0:=by
   by_contra u;let w:=(gY.mp (Eh.mp u).1).1;let z:jL d b:=by by_contra z;exact(Eh.mp u).2 (by simp[kA,z])
   exact y ⟨w,(pQ d b).mpr ((n7 w).mp z)⟩
  rw[u,X8]
lemma Dl{n:Z}(X:Z) (F:(o n->O)->O)(b:o n->Z)(a:Z):lG 1 (λp=>d6 (λi=>(b i:D)) p a) (P X) (λv=>(F (fQ v):W))=∑' d:o n->Z,((aV X F d*f9 d b a:O):W):=by
 let x:=λd:o n->Z=>(∀i,Zr (d i))/\∀p:zq,(dO d p).Nonempty->dO d p∈d6 (λi=>(b i:D)) p a
 change(∑' d:{d // x d},iz 1 d.val *(∏i,(b2 (d.val i):W)) *(F (jR (P X) d.val).ofLp:W))=_
 refine(Tq {d | x d} (λd=>iz 1 d *(∏i,(b2 (d i):W)) *(F (jR (P X) d).ofLp:W))).trans ?_
 apply tsum_congr;intro d;by_cases y:x d
 ·rw[Av (show d∈{d | x d} from y),Oo y.1]
  let z:=(pW y.1).mpr ((tw d b a).mp y.2);simp[aV,f9,kY z,bQ,N5,VU,EP,bS]
  change((bD d).totient:W)⁻¹*(∏i,(b2 (d i):W)) *(F (e6 X d):W)=_
  ring
 ·rw[At (show d∉{d | x d} from y)]
  let u:aV X F d*f9 d b a=0:=by
   by_contra u;let w:=(gY.mp (Eh.mp u).1).1;let z:jY d b a:=by by_contra z;exact(Eh.mp u).2 (by simp[f9,z])
   exact y ⟨w,(tw d b a).mpr ((pW w).mp z)⟩
  rw[u,X8]
lemma tA{n X:Z}(z:2<=X){F:(o n->O)->O}{Z9:O}(cD:eo F Z9){d:o n->Z}(v:aV X F d≠0):d∈g4 n ⌊eY (Z9*P (X:O))⌋₊:=by
 obtain⟨u,y⟩:=gY.mp v;let x:∀i,0<d i:=λi=>eS (u i).ne_zero;refine d0.mpr ⟨Qf.mpr ?_,?_⟩
 ·intro i
  exact bu.mpr ⟨x i,vT z cD x y i⟩
 ·exact(eN (ef _).le).mpr (q5 z cD x y)
lemma vI{n X:Z}(y:2<=X){F:(o n->O)->O}{Z9:O}(cD:eo F Z9)(b:o n->Z):lG 0 (gP (λi=>(b i:D))) (P X)
  (λv=>(F (fQ v):W))=(kT X F Z9 b:W):=by
 rw[A8,kT,bb];apply Tm;intro d z;let x:aV X F d=0:=by by_contra x;exact z (tA y cD x)
 simp[x,uL,X8]
lemma wT{n X:Z}(y:2<=X){F:(o n->O)->O}{Z9:O}(cD:eo F Z9)(b:o n->Z)(a:Z):lG 1 (λp=>d6 (λi=>(b i:D)) p a) (P X)
  (λv=>(F (fQ v):W))=(lU X F Z9 b a:W):=by
 rw[Dl,lU,bb];apply Tm;intro d z;let x:aV X F d=0:=by by_contra x;exact z (d0.mpr ⟨tA y cD x,(gY.mp x).1⟩)
 simp[x,uL,X8]
lemma EZ{x:Type*}[Y x](Φ:Zu (hG O x) W)(K:hG O x->W){R B:O}(z:0<R)(d:0<=B)(j:AEStronglyMeasurable K z2) (y:∀u,‖K u‖<=B)(k:Z):‖∫u in {u | R<‖u‖},Φ u*K u‖<=(B/R^k)*∫u,‖u‖^k*‖Φ u‖:=by
 let S:hW (hG O x):={u | R<‖u‖};let t:J8x S:=(isOpen_lt jn Jq).measurableSet;let r:ds (λu=>Φ u*K u):=Φ.integrable.mul_bdd j (KG y)
 let v:ds (λu:hG O x=>‖u‖^k*‖Φ u‖):=pg z2 Φ k
 let e:∀ᵐ u ∂z2.restrict S,‖Φ u*K u‖<=(B/R^k)*(‖u‖^k*‖Φ u‖):=by
  filter_upwards[dt t] with u c
  let w:R^k<=‖u‖^k:=qq z.le c.le k;rw[qT];let Wr:1<=‖u‖^k/R^k:=(Vc (qx z k)).mpr w
  calc
   ‖Φ u‖*‖K u‖<=‖Φ u‖*B:=kw (y u) (qa _)
   _<=(‖Φ u‖*B)*(‖u‖^k/R^k):=HB (by positivity) Wr
   _=(B/R^k)*(‖u‖^k*‖Φ u‖):=by ring
 calc
  _<=∫u in S,‖Φ u*K u‖:=z1 _
  _<=∫u in S,(B/R^k)*(‖u‖^k*‖Φ u‖):=integral_mono_ae r.integrableOn.norm ((v.const_mul _).integrableOn) e
  _<=∫u,(B/R^k)*(‖u‖^k*‖Φ u‖):=z0 (v.const_mul _) (by filter_upwards[] with u;positivity)
  _=_:=dv _ _
lemma rE{y:Type*}[Y y]{δ R:Z}(x:δ<=1) (A:Z->N (N y)){L:O}(v:0<L) (z:∀p:zq,∀S∈A p,(fP S)) (w:∀p:zq,(A p).card<=R):h9 (λu:hG O y=>∑' d:cZ A,aZ δ d.val (f6 L u)):=by
 refine continuous_tsum (λd=>l5 δ d.val L) (og x A (λ_=>(L⁻¹:O)) (kc.mpr v) z w (λ_=>by simp)) ?_
 intro d u;exact(kZ δ d.val L u).le
lemma rF{y:Type*}[Y y]{δ R:Z}(x:δ<=1) (A:Z->N (N y)){L:O}(v:0<L) (z:∀p:zq,∀S∈A p,(fP S)) (w:∀p:zq,(A p).card<=R)(u:hG O y):‖∑' d:cZ A,aZ δ d.val (f6 L u)‖<=eY ((2*R)*P (u1 ((1+L⁻¹:O):W)).re):=by
 exact(HN (og x A _ (kc.mpr v)
  z w (by intro i;simp))).trans
  (Kh x A _ (kc.mpr v) z w (by intro i;simp))
lemma Jb{y:Type*}[Y y]{δ R:Z}(x:δ<=1) (A:Z->N (N y)){L U:O}(v:0<L)(j:0<U) (z:∀p:zq,∀S∈A p,(fP S)) (w:∀p:zq,(A p).card<=R) (Φ:Zu (hG O y) W)(k:Z):‖∫u in {u | U<‖u‖},Φ u *
  (∑' d:cZ A,aZ δ d.val (f6 L u))‖<=(eY ((2*R)*P (u1 ((1+L⁻¹:O):W)).re)/U^k)*∫u,‖u‖^k*‖Φ u‖:=by
 apply EZ Φ _ j (ef _).le (rE x A v z w).aestronglyMeasurable (rF x A v z w)
lemma A9:∃L₀>0,∀L:O,L₀<=L->∀R:Z,eY ((2*R)*P (u1 ((1+L⁻¹:O):W)).re)<=((3/2)*L)^(2*R):=by
 obtain⟨c,r,w,y,SD⟩:=En;refine⟨1+w⁻¹,by positivity,λL t R=>?_⟩;let x:0<L:=km (by positivity) t
 let Ya:L⁻¹<w:=(inv_lt_comm₀ x y).mpr (by linarith);let z:‖(L⁻¹:W)‖=L⁻¹:=by rw[show(L⁻¹:W)=((L⁻¹:O):W) by simp,bM,en,jH (kc.mpr x)]
 let v:=(SD (L⁻¹:W) (WG (mod_cast x.ne')) (by rw[z];exact Ya)).2.2;rw[qT,z] at v
 let e:(u1 ((1+L⁻¹:O):W)).re<=(3/2)*L:=by
  let j:((1+L⁻¹:O):W)=1+(L⁻¹:W):=by simp
  rw[j];apply(bd _).trans
  calc
   _=L*(L⁻¹*‖u1 (1+(L⁻¹:W))‖):=by field_simp
   _<=L*(3/2):=kw v x.le
   _=_:=by ring
 let u:0<(u1 ((1+L⁻¹:O):W)).re:=riemannZeta_re_pos_of_one_lt (by linarith[kc.mpr x])
 calc
  _=(u1 ((1+L⁻¹:O):W)).re^(2*R):=by rw[show(2:O)*R=((2*R:Z):O) by norm_cast,Ď,ee u]
  _<=_:=qq u.le e _
lemma Kj{x:Type*}(i:x):jc {i} = {{i}}:=by
 ext S;simp[jc,N.subset_singleton_iff];aesop
lemma Pq{x:Type*}[QF x]{i j:x}(u:i≠j):jc {i,j} = {{i},{j},{i,j}}:=by
 ext S;simp[jc,bz,KI,d2,N.mem_singleton];constructor
 ·rintro⟨y,z⟩
  let h:S=∅∨S={i}∨S={j}∨S={i,j}:=by let v:=KI.mpr z;simp[N.powerset_insert] at v;aesop
  exact h.resolve_left (y)
 ·rintro(rfl|rfl|rfl) <;> simp
lemma Oq{x:Type*}(i:x)(w:x->W):oX {i} w=w i:=by
 simp[oX,Kj]
lemma RW{y:Type*}[QF y]{i j:y}(x:i≠j)(w:y->W):oX {i,j} w=w i*w j/(w i+w j):=by
 rw[oX,Pq x];let z:({j}:N y)≠{i,j}:=by simp[KJ,x]
 let u:({i}:N y)≠{j}:=by simp[x]
 let v:({i}:N y)≠{i,j}:=by simp[KJ,x.symm]
 simp[z,u,v,x,jq];ring
@[simp] lemma uZ (y:Z):c7 y=∑p∈XJ y,(1:O)/p:=by
 simp[c7,g8,Dc];exact N.sum_subtype_of_mem (λp:Z=>(p:O)⁻¹) (λp hp=>(B3.mp hp).2)
lemma u6:Monotone dS:=by intro m n x;unfold dS;gcongr;norm_num
lemma m5(y:Z):0<=c7 y:=by unfold c7;exact dj (λ_ _=>by positivity)
lemma Nr{x:O}(y:0<=x)(z:x<=1):eY x-1<=2*x:=by
 let h:=O.norm_exp_sub_one_sub_id_le (x:=x) (by simpa[en,j1 y] using z);rw[en,en,j1 y] at h;let u:=(hm.mp h).2;nlinarith[kz y (uC.mpr z)]
def jg(R:Z)(s:O)(y:Z):O:=eY (4*R*c7 y)*(eY (2*R)*6*R*P y*(y:O)^(-s)*c7 y+2*(eY (dS R/(y:O))-1))
lemma Kk{x:Type*}[Y x]{δ:Z}(u:δ<=1) (A:Z->N (N x))(B:N (N x)) (z:x->W)(e:∀i,0<=(z i).re){y R:Z}(t:2<=y) (j:∀p:zq,(A p).card<=R)(v:B.card<=R) (w:∀p:zq,y<(p:Z)->A p=B){s:O} (Ro:∑i,‖z i‖<=(y:O)^(-s)):
 ‖g5 δ A B z-g5 δ A B (λ_=>0)‖<=jg R s y:=by
 apply(Nk u A B z e t j v w).trans;unfold jg;let r:0<=P (y:O):=ej (mod_cast(by omega:1<=y));let d:=m5 y;let c:=u6 v;gcongr
lemma m6(a:O){s:O}(x:0<s):bf (λy:Z=>(P (y:O))^a/(y:O)^s) bg (𝓝 0):=(Fz a x).tendsto_div_nhds_zero.comp (uF (R:=O))
lemma Km(R:Z){s:O}(q:0<s):bf (jg R s) bg (𝓝 0):=by
 let c:O:=eY 1;let a:O:=4*R*c;let M:O:=eY a;let K:O:=dS R
 let E₁:Z->O:=λy=>(M*eY (2*R)*6*R*c)*((P (y:O))^(a+2)/(y:O)^s)
 let E₂:Z->O:=λy=>(4*M*K)*((P (y:O))^a/(y:O));let r:bf E₁ bg (𝓝 0):=by simpa[qD,E₁] using(m6 (a+2) q).const_mul _
 let t:bf E₂ bg (𝓝 0):=by
  simpa[qD,ew,E₂] using (m6 a (s:=1) uK).const_mul (4*M*K)
 let u:∀ᶠ y:Z in bg,0<=jg R s y/\jg R s y<=E₁ y+E₂ y:=by
  let l:=h5.comp (uF (R:=O))
  filter_upwards[oW,l.eventually_ge_atTop 1,(uF (R:=O)).eventually_ge_atTop (kp K 1)] with y b d v
  change 1<=P (y:O) at d;let z:(0:O)<y:=km uK ((kj _ _).trans v)
  let Q:0<=K:=kd R;let j:K/(y:O)<=1:=(jy z).mpr ((ki _ _).trans v);let S:=m5 y;let e:c7 y<=c*(1+P (P y)):=by simpa[uZ,c] using b
  let i:c7 y<=c*P y:=by apply e.trans;apply kw _ (ef _).le;linarith[ei (show 0<P (y:O) by linarith)]
  let g:eY (4*R*c7 y)<=M*(P (y:O))^a:=by
   calc
    _<=eY (4*R*(c*(1+P (P y)))):=by gcongr
    _=_:=by rw[er (show 0<P (y:O) by linarith)];dsimp[M,a];rw[<-eZ];congr 1;ring
  let w:eY (K/(y:O))-1<=2*(K/(y:O)):=Nr (by positivity) j
  let x:0<=eY (K/(y:O))-1:=uC.mpr (BB (by positivity));constructor
  ·unfold jg
   exact kz (ef _).le (jb (by positivity) (kz (by norm_num) x))
  ·calc
    _<=(M*(P (y:O))^a)*(eY (2*R)*6*R*P y*(y:O)^(-s)*(c*P y)+4*K/(y:O)):=by
     unfold jg
     apply kv g ?_ (jb (by positivity) (kz (by norm_num) x)) (by positivity)
     gcongr
     calc
      _<=2*(2*(K/(y:O))):=kw w (by norm_num)
      _=_:=by ring
    _=E₁ y+E₂ y:=by dsimp[E₁,E₂];rw[eu z.le,ep (show 0<P (y:O) by linarith),O.rpow_two];ring
 apply Eu
 ·exact u.mono (λ_=>And.left)
 ·exact u.mono (λ_=>And.right)
 ·simpa[ji] using r.add t
section Rz
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*}[hS V][hJ O V]
 [hI O V] [hO V] [h8 V]
open LineDeriv
lemma Mt(x:Zu V W)(m u:V):je (∂_{m} x) u= -QS*(ka O u m:W)*je x u:=by
 let y:(ka O · m).HasTemperateGrowth:=by fun_prop
 simp[je,Zu.fourierInv_lineDerivOp_eq,Ap,ph,Aq,xG,Zu.smulLeftCLM_apply y,HY,u2,be]
 push_cast;field_simp
lemma RA(x H:Zu V W)(u:V):je (x+H) u=je x u+je H u:=by
 simp[je,FourierTransform.fourierInv_add,map_add,smul_add,BM]
lemma xO(c:W)(x:Zu V W)(u:V):je (c • x) u=c*je x u:=by
 simp[je,FourierTransform.fourierInv_smul,WY,Ap,be,u2];ring
def o9(y:V→L[O] O)(m:V)(x:Zu V W):Zu V W:=(y m:W) • x+(-1:W) • (∂_{m} x)
lemma Dm(y:V→L[O] O)(m:V) (x:Zu V W)(u:V):je (o9 y m x) u =((y m:W)+QS*(ka O u m:W))*je x u:=by
 rw[o9,RA,xO,xO,Mt]
 ring
omit [hI O V] [hO V] [h8 V] in
lemma Nu(y:V→L[O] O)(F:V->W) (j:Zc F)(u:G O ∞ F)(m v:V):o9 y m (qK y F j u) v=bG (y v:W)*(-QJ O F v m):=by
 have w:=bN.hasFDerivAt.comp v y.hasFDerivAt;have t:=w.cexp
 have e:=t.mul ((u.differentiable (by simp)).differentiableAt.hasFDerivAt (x:=v));simp only[o9,BM,Ap,u2,Zu.lineDerivOp_apply_eq_fderiv,BG]
 change(y m:W)*(bG (y v:W)*F v)+ -1*(QJ O (λv=>bG (y v:W)*F v) v m)=_
 have z:=jk (λA:V→L[O] W=>A m) e.fderiv
 simp only[Aq,BM,Ap,Yu.comp_apply,na,u2] at z
 change(QJ O (λx=>bG (y x:W)*F x) v) m=bG (y v:W)*QJ O F v m+F v*(bG (y v:W)*(y m:W)) at z;rw[z];ring
omit [hI O V] [hO V] [h8 V] in
lemma pC(F:V->W)(x:G O ∞ F)(m:V):G O ∞ (λv=>-QJ O F v m):=by
 exact(x.fderiv_right (by simp)).clm_apply jm |>.neg
omit [hI O V] [hO V] [h8 V] in
lemma Bc(x:V→L[O] O)(F:V->W) (z:Zc F)(y:G O ∞ F)(m:V):o9 x m (qK x F z y) =qK x (λv=>-QJ O F v m) (z.fderiv_apply O m |>.neg)
   (pC F y m):=by
 ext v;exact Nu x F z y m v
lemma DZ(x:V→L[O] O)(F:V->W) (z:Zc F)(y:G O ∞ F)(m u:V):bU x (λv=>-QJ O F v m) (z.fderiv_apply O m |>.neg) (pC F y m) u =((x m:W)+QS*(ka O u m:W))*bU x F z y u:=by
 unfold bU;rw[<-Bc,Dm]
def dL(ms:Q9 V)(F:V->W):V->W:=ms.foldr (λm H v=>-QJ O H v m) F
omit [hI O V] [hO V] [h8 V] in
lemma k3(ms:Q9 V)(F:V->W)(x:Zc F):Zc (dL ms F):=by
 induction ms with
 | nil=>exact x
 | cons m ms ih=>exact(ih.fderiv_apply O m).neg
omit [hI O V] [hO V] [h8 V] in
lemma lB(ms:Q9 V)(F:V->W)(x:G O ∞ F):G O ∞ (dL ms F):=by
 induction ms with
 | nil=>exact x
 | cons m ms ih=>exact pC _ ih m
lemma qL(x:V→L[O] O)(ms:Q9 V)(F:V->W) (z:Zc F)(y:G O ∞ F)(u:V):bU x (dL ms F) (k3 ms F z) (lB ms F y) u =(ms.map (λm=>((x m:W)+QS*(ka O u m:W)))).prod *bU x F z y u:=by
 induction ms with
 | nil=>simp[dL]
 | cons m ms ih=>
  change bU x (λv=>-QJ O (dL ms F) v m) _ _ u=_
  rw[DZ x (dL ms F) (k3 ms F z) (lB ms F y),ih]
  simp[ħ,Q9.prod_cons,ks]
lemma oH(x:V→L[O] O)(ms:Q9 V)(F:V->W) (z:Zc F)(y:G O ∞ F)(v:V):(∫u:V,bU x F z y u *(ms.map (λm=>((x m:W)+QS*(ka O u m:W)))).prod*bG (-(x v:W)-QS*(ka O u v:W)))=dL ms F v:=by
 rw[<-qv x (dL ms F) (k3 ms F z) (lB ms F y) v]
 apply du
 filter_upwards[] with u
 rw[qL,kt (bU x F z y u)]
end Rz
def gJ{x:Type*}(B:N (N x))(w:x->W):W:=∏S∈B,(∑i∈S,w i)^(-((-1:D)^S.card))
def kQ{x:Type*}(B:N (N x))(z:x->W):W:=∏S∈B,((∑i∈S,z i)*u1 (1+∑i∈S,z i))^((-1:D)^S.card)
lemma Qz{x y:Type*}[Y x](b:x->y) (R:N y)(w:x->W):gJ (cP b R) w=∏r∈R,oX (dn.filter λi=>b i=r) w:=by
 unfold gJ cP oX;rw[N.prod_biUnion];intro r _ s _ z;exact p8 b z
lemma Lg{x:Type*}(B:N (N x)) (w:x->W){c:W}(y:c≠0){t:Z} (z:(∑S∈B,(-1:D)^S.card)= -(t:D)):gJ B (λi=>c*w i)=c^t*gJ B w:=by
 unfold gJ;simp_rw[<-dE,mul_zpow];rw[AT,M5 _ _ y,FQ,z,FG,Vu]
lemma Dp{x:Type*}(B:N (N x))(z:x->W) (u:∀S∈B,∑i∈S,z i≠0):lW B z=gJ B z*kQ B z:=by
 unfold lW gJ kQ;rw[<-AT];apply zk rfl;intro S y;rw[mul_zpow,<-ks,<-Vs (u S y),neg_add_cancel,zpow_zero,qn]
lemma E0{x:Type*}[Y x](B:N (N x))(z:∀S∈B,(fP S))(u:x->O){U:O}(j:0<=U)(w:∀i,|u i|<=U):‖gJ B (λi=>cV (u i))‖<=((kp (dp x) 1:Z)*(1+U):O)^B.card:=by
 let y:(1:O)<=(kp (dp x) 1:Z)*(1+U):=by
  let h:(1:O)<=(kp (dp x) 1:Z):=mod_cast kj _ _
  nlinarith
 rw[gJ,Bs]
 calc
  _<=∏_S∈B,((kp (dp x) 1:Z)*(1+U):O):=by
   apply AX (λ_ _=>qa _);intro S v;rcases V5 D S.card with h | h
   ·rw[h,Bu,Bo]
    exact(inv_le_one_of_one_le₀ (xg (z S v) u)).trans y
   ·rw[h,FG,Df]
    apply(xB S u (λi _=>w i)).trans;apply kx _ (by positivity);exact_mod_cast(U0 S).trans (ki _ _)
  _=_:=by simp
lemma Gt{v:Type*}(B:N (N v))(z:v->W){c u:O}(j:0<c)(w:0<=u) (y:∀S∈B,‖(∑i∈S,z i)*u1 (1+∑i∈S,z i)-1‖<=c*u/\1/2<=‖(∑i∈S,z i)*u1 (1+∑i∈S,z i)‖/\‖(∑i∈S,z i)*u1 (1+∑i∈S,z i)‖<=3/2):
 ‖kQ B z-1‖<=2^B.card*(B.card*(2*c*u)):=by
 apply O6 _ _ (by norm_num:(1:O)<=2)
 ·intro S x
  rcases V5 D S.card with h | h
  ·rw[h,Df]
   linarith[(y S x).2.2]
  ·rw[h,Bu,Bo]
   exact(inv_le_comm₀ (by linarith[(y S x).2.1]:0<‖(∑i∈S,z i)*u1 (1+∑i∈S,z i)‖) (by norm_num)).mpr (by simpa[Dc] using(y S x).2.1)
 ·intro S x
  rcases V5 D S.card with h | h
  ·rw[h,Df]
   nlinarith[(y S x).1]
  ·rw[h,Bu]
   exact(Qv (y S x).2.1).trans (by nlinarith[(y S x).1])
lemma E3:∃c>0,∃ w>0,∀ {x:Type*} [Y x] (B:N (N x)),(∀S∈B,(fP S))->∀u:x->O,∀ {L U:O},0<L->0<=U->(∀i,|u i|<=U)->(dp x:O)*(1+U)/L<w->‖kQ B (λi=>cV (u i)/(L:W))-1‖<=
   2^B.card*(B.card*(2*c*((dp x:O)*(1+U)/L))):=by
 obtain⟨c,z,w,v,SD⟩:=En;refine⟨c,z,w,v,?_⟩;intro x _ B d u L U y q b oA;apply Gt B _ z (by positivity);intro S g
 let j:(∑i∈S,cV (u i)/(L:W)) =(∑i∈S,cV (u i))/(L:W):=(dZ _ _ _).symm
 let r:(∑i∈S,cV (u i)/(L:W))≠0:=by rw[j];exact NG (s6 (d S g) u) (mod_cast y.ne')
 let t:‖∑i∈S,cV (u i)/(L:W)‖<=(dp x:O)*(1+U)/L:=by rw[j,qS,bM,en,jH y];apply js _ y.le;apply(xB S u (λi _=>b i)).trans;exact kx (mod_cast U0 S) (by positivity)
 let e:=SD _ r (t.trans_lt oA);exact⟨e.1.trans (kw t z.le),e.2⟩
lemma vN{y:Type*} (B:N (N y))(v:∀S∈B,(fP S))(u:y->O){t:Z}(r:(∑S∈B,(-1:D)^S.card)= -(t:D)){L:O}(w:0<L):(L:W)^t*lW B (λi=>cV (u i)/(L:W)) =gJ B (λi=>cV (u i))*kQ B (λi=>cV (u i)/(L:W)):=by
 let x:(L:W)≠0:=mod_cast w.ne'
 let z:∀S∈B,∑i∈S,cV (u i)/(L:W)≠0:=by intro S j;rw[<-dZ];exact NG (s6 (v S j) u) x
 let e:gJ B (λi=>cV (u i)/(L:W)) =(L:W)⁻¹^t*gJ B (λi=>cV (u i)):=by
  simpa[jq,kt] using
   Lg B (λi=>cV (u i)) (WG x) r
 rw[Dp _ _ z,e,WN,<-ks,<-ks,V3 (qs t x),qn]
def e5(R y:Z):O:=eY (4*R*c7 y+dS R/(y:O))
lemma Ep{v:Type*}{δ:Z}(x:δ<=1) (A:Z->N (N v))(B:N (N v)) (z:v->W)(u:∀i,0<=(z i).re){y R:Z}(e:0<y) (d:∀p:zq,(A p).card<=R)(j:B.card<=R) (w:∀p:zq,y<(p:Z)->A p=B):‖g5 δ A B z‖<=e5 R y:=by
 let t:=n9 x A B z u e w;let S:=uY (t.subtype (λp=>p∉g8 y));let r:=Dd x A B z u e w
 let c:‖∏p∈g8 y,jG p δ (A p) B z‖<=eY (4*R*c7 y):=by
  rw[Bs]
  calc
   _<=∏p∈g8 y,eY (4*R*(p:O)⁻¹):=by
    apply AX (λ_ _=>qa _);intro p _;apply(Om p.property.two_le x (A p) B z u).trans;apply ed.mpr;let q:((A p).card:O)<=R:=mod_cast d p
    let a:(B.card:O)<=R:=mod_cast j
    let l:0<=(p:O)⁻¹:=by positivity
    nlinarith
   _=_:=by rw[<- zw];congr 1;simp[c7,dE]
 let b:‖∏' p:{p:zq // p∉g8 y},jG p.val δ (A p.val) B z‖<=eY (dS R/(y:O)):=by
  let g:=HJ (∏' p:{p:zq // p∉g8 y},jG p.val δ (A p.val) B z) 1
  rw[qb] at g
  let Q:eY (∑' p:{p:zq // p∉g8 y},‖jG p.val δ (A p.val) B z-1‖)<=eY (dS R/(y:O)):=by
   apply ed.mpr;apply r.trans;exact js (u6 j) (by positivity)
  linarith
 unfold g5;rw[zP (g8 y) t,qT];apply(kv c b (qa _) (ef _).le).trans_eq;exact(eZ _ _).symm
lemma zU{x:Type*}[Y x]{δ R:Z}(z:δ<=1) (A:Z->N (N x))(B:N (N x)) (e:∀p:zq,∀S∈A p,(fP S)) (g:∀p:zq,(A p).card<=R) (v:∀S∈B,(fP S)){y:Z}(l:0<y) (j:∀p:zq,y<(p:Z)->A p=B)
 (u:x->O){t:Z}(a:(∑S∈B,(-1:D)^S.card)= -(t:D)){L:O}(c:0<L):(L:W)^t*(∑' d:cZ A,aZ δ d.val (λi=>cV (u i)/(L:W))) =g5 δ A B (λi=>cV (u i)/(L:W))*gJ B (λi=>cV (u i))*kQ B (λi=>cV (u i)/(L:W)):=by
 have w (i:x):(cV (u i)/(L:W)).re=1/L:=by simp[cV,Ċ]
 have q (i:x):0<=(cV (u i)/(L:W)).re:=by rw[w];positivity
 let r:=jI (n9 z A B _ q l j)
 rw[Nm z A B _ (by positivity:0<1/L) e g (λi=>(w i).ge) v r.hasProd]
 let b:=vN B v u a c;change(L:W)^t*(g5 δ A B _*_)=_
 calc
  _=g5 δ A B _*((L:W)^t*lW B _):=by ring
  _=_:=by rw[b];ring
lemma QC{H H₀ K x:W}{E M y:O} (z:‖H-H₀‖<=E)(u:‖H₀‖<=M)(t:‖x-1‖<=y):‖H*K*x-H₀*K‖<=‖K‖*(E*(1+y)+M*y):=by
 let v:0<=E:=(qa _).trans z;let w:0<=M:=(qa _).trans u;let j:‖x‖<=1+y:=by have:=HJ x 1;rw[qb] at this;linarith
 calc
  _=‖K*((H-H₀)*x+H₀*(x-1))‖:=by congr 1;ring
  _<=‖K‖*(‖H-H₀‖*‖x‖+‖H₀‖*‖x-1‖):=by rw[qT];exact kw (by simpa[qT] using(qR ((H-H₀)*x) (H₀*(x-1)))) (qa _)
  _<=_:=by gcongr
lemma Dq:∃c>0,∃ e>0,∀ {x:Type*} [Y x] {δ R:Z},δ<=1->∀(A:Z->N (N x)) (B:N (N x)),(∀p:zq,∀S∈A p,(fP S))->(∀p:zq,(A p).card<=R)->(∀S∈B,(fP S))->B.card<=R->∀ {y:Z},2<=y->(∀p:zq,y<(p:Z)->A p=B)->
  ∀(u:x->O) {t:Z},(∑S∈B,(-1:D)^S.card)= -(t:D)->∀ {L U s:O},0<L->0<=U->(∀i,|u i|<=U)->(dp x:O)*(1+U)/L<e->(∑i,‖cV (u i)/(L:W)‖)<=(y:O)^(-s)->‖(L:W)^t*(∑' d:cZ A,aZ δ d.val (λi=>cV (u i)/(L:W))) -
   g5 δ A B (λ_=>0)*gJ B (λi=>cV (u i))‖<= ‖gJ B (λi=>cV (u i))‖*(jg R s y*(1+2^B.card*(B.card*(2*c*((dp x:O)*(1+U)/L))))+e5 R y*(2^B.card*(B.card*(2*c*((dp x:O)*(1+U)/L))))):=by
 obtain⟨c,a,e,j,SD⟩:=E3;refine⟨c,a,e,j,?_⟩;intro x _ δ R z A B b w r Rb y H v u t l L U s g q Q oA Ro;rw[zU z A B b w r (by omega) v u l g];apply QC
 ·exact Kk z A B _
   (λi=>by simp[cV,Ċ];positivity) H w Rb v Ro
 ·exact Ep z A B _ (by simp) (by omega) w Rb v
 ·exact SD B r u g q Q oA
def eD{x:Type*}(B:N (N x)) (u:hG O x):W:=gJ B (λi=>cV (u i))
lemma wB{x:Type*}[Y x](B:N (N x))(y:∀S∈B,(fP S)):h9 (eD B):=by
 unfold eD gJ;apply NE;intro S z;apply h9.zpow₀
 ·apply continuous_finsetSum
  intro i _;unfold cV;fun_prop
 ·intro u
  exact Or.inl (s6 (y S z) (λi=>u i))
lemma qU{x:Type*}[Y x](B:N (N x))(y:∀S∈B,(fP S))(u:hG O x):‖eD B u‖<=((kp (dp x) 1:Z):O)^B.card*2^(B.card-1)*(1+‖u‖^B.card):=by
 apply(E0 B y (λi=>u i) (qa _) (λi=>by simpa[en] using f4 u i)).trans
 rw[q3,ks];gcongr;simpa[qp] using add_pow_le (by norm_num:(0:O)<=1) (qa u) B.card
lemma tB{x:Type*}[Y x](Φ:Zu (hG O x) W)(k:Z):ds (λu=>‖Φ u‖*(1+‖u‖^k)):=by
 let y:=Φ.integrable.norm.add (pg z2 Φ k);apply y.congr
 filter_upwards[] with u
 dsimp;ring
end
section
lemma lJ{x:Type*}[Y x](Φ:Zu (hG O x) W) (B:N (N x))(y:∀S∈B,(fP S)):ds (λu=>Φ u*eD B u):=by
 have z:=(tB Φ B.card).const_mul (((kp (dp x) 1:Z):O)^B.card*2^(B.card-1))
 apply z.mono' ((Φ.continuous.mul (wB B y)).aestronglyMeasurable)
 filter_upwards[] with u
 simp only[Pi.mul_apply];rw[qT]
 calc
  _<=‖Φ u‖*(((kp (dp x) 1:Z):O)^B.card*2^(B.card-1)*(1+‖u‖^B.card)):=kw (qU B y u) (qa _)
  _=_:=by ring
def dD{x:Type*}[Y x](Φ:Zu (hG O x) W)(B:N (N x)):W:=∫u,Φ u*eD B u
def lK{x:Type*}[Y x](Φ:Zu (hG O x) W)(B:N (N x)):O:=∫u,‖Φ u*eD B u‖
lemma Lh{x:Type*}[Y x](Φ:Zu (hG O x) W) (B:N (N x))(w:∀S∈B,(fP S)) (S:hW (hG O x))(j:J8x S) (f:hG O x->W)(v:zD (λu=>Φ u*f u) S) (H:W){E:O}(r:0<=E) (t:∀u∈S,‖f u-H*eD B u‖<=‖eD B u‖*E):
 ‖(∫u in S,Φ u*f u)-H*(∫u in S,Φ u*eD B u)‖<=lK Φ B*E:=by
 have y:=lJ Φ B w;have z:zD (λu=>Φ u*(H*eD B u)) S:=by simpa only[ky] using(y.const_mul H).integrableOn (s:=S)
 have Yb:H*(∫u in S,Φ u*eD B u)=∫u in S,Φ u*(H*eD B u):=by
  rw[<-dv];congr 1;ext u;ring
 rw[Yb,<-integral_sub v z]
 calc
  _<=∫u in S,‖Φ u*f u-Φ u*(H*eD B u)‖:=z1 _
  _<=∫u in S,‖Φ u*eD B u‖*E:=by
   apply integral_mono_ae (v.sub z).norm (y.norm.mul_const E).integrableOn
   filter_upwards[dt j] with u e
   simp only[Pi.sub_apply];rw[<-q4,qT,qT];nlinarith[kw (t u e) (qa (Φ u))]
  _<=∫u,‖Φ u*eD B u‖*E:=z0 (y.norm.mul_const E) (by filter_upwards[] with u;positivity)
  _=lK Φ B*E:=by rw[integral_mul_const];rfl
lemma nZ(R:Z){s:O}(j:0<s):bf (λy:Z=>e5 R y/(y:O)^s) bg (𝓝 0):=by
 let c:O:=eY 1;let a:O:=4*R*c;let M:O:=eY (a+dS R);let z:=(m6 a j).const_mul M;apply Eu _ _ (by simpa[qD] using z)
 ·filter_upwards[] with y
  unfold e5;positivity
 ·let t:=h5.comp (uF (R:=O))
  filter_upwards[oW,t.eventually_ge_atTop 1,(uF (R:=O)).eventually_ge_atTop 1] with y w v e
  change 1<=P (y:O) at v;let x:0<P (y:O):=by linarith
  let r:c7 y<=c*(1+P (P y)):=by simpa[uZ,c] using w
  let d:dS R/(y:O)<=dS R:=jz (kd R) e
  let u:e5 R y<=M*(P (y:O))^a:=by
   calc
    _<=eY (4*R*(c*(1+P (P y)))+dS R):=by unfold e5;gcongr
    _=_:=by rw[er x];dsimp[M,a];rw[<-eZ];congr 1;ring
  calc
   _<=(M*(P (y:O))^a)/(y:O)^s:=js u (ev (by positivity) _)
   _=M*((P (y:O))^a/(y:O)^s):=by ring
def kq(R:Z)(c s:O)(y:Z):O:=jg R s y*(1+(2^R*(R*(2*c)))*(y:O)^(-s))+e5 R y*(2^R*(R*(2*c)))*(y:O)^(-s)
lemma Lj(R:Z)(c:O){s:O}(z:0<s):bf (kq R c s) bg (𝓝 0):=by
 let j:bf (λy:Z=>(y:O)^(-s)) bg (𝓝 0):=(Ex z).comp (uF (R:=O))
 let v:=(Km R z).mul ((uE (x:=(1:O))).add (j.const_mul (2^R*(R*(2*c)))))
 let u:=(nZ R z).mul_const (2^R*(R*(2*c)))
 let w:(λy:Z=>e5 R y/(y:O)^s*(2^R*(R*(2*c)))) =(λy:Z=>e5 R y*(2^R*(R*(2*c)))*(y:O)^(-s)):=by
  ext y;rw[eu (by positivity:(0:O)<=y)];ring
 rw[w] at u;unfold kq;simpa[uL,qD,ji,uJ] using v.add u
lemma rV{x:Type*}[Y x](Φ:Zu (hG O x) W) (B:N (N x))(y:∀S∈B,(fP S))(k:Z):ds (λu=>‖u‖^k*‖Φ u*eD B u‖):=by
 have z:=((pg z2 Φ k).add (pg z2 Φ (k+B.card))).const_mul (((kp (dp x) 1:Z):O)^B.card*2^(B.card-1))
 apply z.mono' ((Jq.pow k).mul ((Φ.continuous.mul (wB B y)).norm)).aestronglyMeasurable
 filter_upwards[] with u
 simp only[Pi.mul_apply,Pi.pow_apply,Pi.add_apply];rw[O.norm_of_nonneg (by positivity),qT]
 calc
  _<=‖u‖^k*(‖Φ u‖*((((kp (dp x) 1:Z):O)^B.card*2^(B.card-1))*(1+‖u‖^B.card))):=by
   gcongr;exact qU B y u
  _=_:=by rw[Em];ring
lemma Je{V:Type*}[hS V]
 [hO V][h8 V](x:Measure V)(f:V->W)(j:ds f x)(k:Z)(z:ds (λu=>‖u‖^k*‖f u‖) x){U:O}(y:0<U):‖∫u in {u | U<‖u‖},f u ∂x‖<=(∫u,‖u‖^k*‖f u‖ ∂x)/U^k:=by
 let S:hW V:={u | U<‖u‖};let w:J8x S:=measurableSet_lt HH Jq.measurable
 let v:∀ᵐ u ∂x.restrict S,‖f u‖<=(U^k)⁻¹*(‖u‖^k*‖f u‖):=by
  filter_upwards[dt w] with u e
  let t:U^k<=‖u‖^k:=qq y.le e.le k;let r:1<=(U^k)⁻¹*‖u‖^k:=by rw[<-div_eq_inv_mul];exact(Vc (qx y k)).mpr t
  calc
   _<=((U^k)⁻¹*‖u‖^k)*‖f u‖:=by nlinarith[qa (f u)]
   _=_:=by ring
 calc
  _<=∫u in S,‖f u‖ ∂x:=z1 _
  _<=∫u in S,(U^k)⁻¹*(‖u‖^k*‖f u‖) ∂x:=integral_mono_ae j.integrableOn.norm ((z.const_mul _).integrableOn) v
  _<=∫u,(U^k)⁻¹*(‖u‖^k*‖f u‖) ∂x:=z0 (z.const_mul _) (by filter_upwards[] with u;positivity)
  _=_:=by rw[dv];ring
lemma Jg{x:Type*}[Y x](Φ:Zu (hG O x) W) (B:N (N x))(y:∀S∈B,(fP S))(k:Z){U:O}(z:0<U):‖∫u in {u | U<‖u‖},Φ u*eD B u‖<=(∫u,‖u‖^k*‖Φ u*eD B u‖)/U^k:=Je z2 _ (lJ Φ B y) k (rV Φ B y k) z
lemma wC(R:Z)(s:O){y:Z}(x:1<=y):0<=jg R s y:=by
 let u:0<=P (y:O):=ej (mod_cast x);let v:=m5 y;let z:0<=eY (dS R/(y:O))-1:=uC.mpr (BB (by exact k2 (kd R) (by positivity)))
 unfold jg;positivity
lemma Mv(R:Z){c:O}(z:0<=c)(s:O){y:Z}(x:1<=y):0<=kq R c s y:=by
 let u:=wC R s x;let v:0<=e5 R y:=(ef _).le;unfold kq;positivity
lemma Jh{x:Type*}[Y x](u:x->O){L U:O}(y:0<L)(z:∀i,|u i|<=U):(∑i,‖cV (u i)/(L:W)‖)<=(dp x:O)*(1+U)/L:=by
 calc
  _<=∑_i:x,(1+U)/L:=by apply df;intro i _;rw[qS,bM,en,jH y];apply js _ y.le;exact(M6 (u i)).trans (by linarith[z i])
  _=_:=by simp;ring
lemma tW:∃c>0,∃ j>0,∀ {x:Type*} [Y x] {δ R:Z},δ<=1->∀(A:Z->N (N x)) (B:N (N x)),(∀p:zq,∀S∈A p,(fP S))->(∀p:zq,(A p).card<=R)->(∀S∈B,(fP S))->B.card<=R->∀ {y:Z},2<=y->(∀p:zq,y<(p:Z)->A p=B)->
  ∀(u:x->O) {t:Z},(∑S∈B,(-1:D)^S.card)= -(t:D)->∀ {L U s:O},0<L->0<=U->(∀i,|u i|<=U)->(dp x:O)*(1+U)/L<j->(dp x:O)*(1+U)/L<=(y:O)^(-s)->‖(L:W)^t*(∑' d:cZ A,aZ δ d.val (λi=>cV (u i)/(L:W))) -
   g5 δ A B (λ_=>0)*gJ B (λi=>cV (u i))‖<= ‖gJ B (λi=>cV (u i))‖*kq R c s y:=by
 obtain⟨c,E,j,w,SH⟩:=Dq;refine⟨c,E,j,w,?_⟩;intro x _ δ R v A B q H a Rb y T b u t K L U s e F r oA Ro
 apply(SH v A B q H a Rb T b u K e F r oA ((Jh u e r).trans Ro)).trans
 let l:=wC R s (show 1<=y by omega);let M:(B.card:O)<=R:=mod_cast Rb
 let h2:(2:O)^B.card<=2^R:=qr (by norm_num) Rb
 let z:2^B.card*(B.card*(2*c*((dp x:O)*(1+U)/L)))<=(2^R*(R*(2*c)))*(y:O)^(-s):=by
  calc
   _<=2^R*(R*(2*c*(y:O)^(-s))):=by gcongr
   _=_:=by ring
 unfold kq;let Q:0<=e5 R y:=(ef _).le;let g:=kw z Q;apply kw _ (qa _);apply jJ
 ·exact kw (ja z 1) l
 ·calc
   _<=e5 R y*((2^R*(R*(2*c)))*(y:O)^(-s)):=g
   _=_:=by ring
lemma Bd{y:Type*}[Y y]{δ R:Z} (x:δ<=1)(A:Z->N (N y)){L:O}(v:0<L) (z:∀p:zq,∀S∈A p,(fP S)) (w:∀p:zq,(A p).card<=R) (Φ:Zu (hG O y) W):ds (λu=>Φ u*(∑' d:cZ A,aZ δ d.val (f6 L u))):=by
 exact Φ.integrable.mul_bdd (rE x A v z w).aestronglyMeasurable (KG (rF x A v z w))
lemma Lk{V:Type*}[hO V](x:Measure V)(f g:V->W)(v:ds f x)(w:ds g x) (S:hW V)(y:J8x S)(H:W){E:O} (z:‖(∫u in S,f u ∂x)-H*(∫u in S,g u ∂x)‖<=E):‖(∫u,f u ∂x)-H*(∫u,g u ∂x)‖<=
  E+‖∫u in Sᶜ,f u ∂x‖+‖H‖*‖∫u in Sᶜ,g u ∂x‖:=by
 rw[<-integral_add_compl y v,<-integral_add_compl y w]
 calc
  _=‖((∫u in S,f u ∂x)-H*(∫u in S,g u ∂x)) +((∫u in Sᶜ,f u ∂x)-H*(∫u in Sᶜ,g u ∂x))‖:=by congr 1;ring
  _<=‖(∫u in S,f u ∂x)-H*(∫u in S,g u ∂x)‖+‖(∫u in Sᶜ,f u ∂x)-H*(∫u in Sᶜ,g u ∂x)‖:=qR _ _
  _<=E+(‖∫u in Sᶜ,f u ∂x‖+‖H‖*‖∫u in Sᶜ,g u ∂x‖):=by
   apply jJ z
   simpa[qT] using qf (∫u in Sᶜ,f u ∂x) (H*(∫u in Sᶜ,g u ∂x))
  _=_:=by ring
lemma wW:∃c>0,∃ l>0,∀ {x:Type*} [Y x] {δ R:Z},δ<=1->∀(A:Z->N (N x)) (B:N (N x)),(∀p:zq,∀S∈A p,(fP S))->(∀p:zq,(A p).card<=R)->(∀S∈B,(fP S))->B.card<=R->∀ {y:Z},2<=y->(∀p:zq,y<(p:Z)->A p=B)->
  ∀(Φ:Zu (hG O x) W) {t:Z},(∑S∈B,(-1:D)^S.card)= -(t:D)->∀ {L U s:O},0<L->0<U->(dp x:O)*(1+U)/L<l->(dp x:O)*(1+U)/L<=(y:O)^(-s)->∀k₁ k₂:Z,‖(L:W)^t*(∫u,Φ u*(∑' d:cZ A,aZ δ d.val (f6 L u))) -
   g5 δ A B (λ_=>0)*dD Φ B‖<=lK Φ B*kq R c s y +L^t*(eY ((2*R)*P (u1 ((1+L⁻¹:O):W)).re)/U^k₁)*(∫u,‖u‖^k₁*‖Φ u‖) +e5 R y*(∫u,‖u‖^k₂*‖Φ u*eD B u‖)/U^k₂:=by
 obtain⟨c,K,l,a,SH⟩:=tW
 refine⟨c,K,l,a,?_⟩;intro x _ δ R z A B r e j Rb y hy F Φ t ht L U s w g oA SZ k₁ k₂;let T:=λu:hG O x=>∑' d:cZ A,aZ δ d.val (f6 L u)
 let S:hW (hG O x):={u | ‖u‖<=U};let E:J8x S:=measurableSet_le Jq.measurable HH;let NP:Sᶜ={u | U<‖u‖}:=by ext u;simp[S]
 let hT:ds (λu=>Φ u*T u):=Bd z A w r e Φ;let H:ds (λu=>Φ u*((L:W)^t*T u)):=by simpa[ky] using hT.const_mul ((L:W)^t)
 let hK:=lJ Φ B j
 let Kb:∀u∈S,‖(L:W)^t*T u-g5 δ A B (λ_=>0)*eD B u‖<=‖eD B u‖*kq R c s y:=by
  intro u hu
  let M:∀i,|u i|<=U:=by
   intro i;let hh:|u i|<=‖u‖:=by simpa[en] using f4 u i
   exact hh.trans hu
  exact SH z A B r e j Rb hy F (λi=>u i) ht w g.le M oA SZ
 let he:=Lh Φ B j S E (λu=>(L:W)^t*T u)
  H.integrableOn (g5 δ A B (λ_=>0))
  (Mv R K.le s (y:=y) (by omega)) Kb
 let Q:=Lk z2 (λu=>Φ u*((L:W)^t*T u)) (λu=>Φ u*eD B u) H hK S E (g5 δ A B (λ_=>0)) he
 let q:∀v:hW (hG O x),(∫u in v,Φ u*((L:W)^t*T u))=(L:W)^t*∫u in v,Φ u*T u:=by
  intro v;rw[<-dv];congr 1;ext u;ring
 let Ws:(∫u,Φ u*((L:W)^t*T u))=(L:W)^t*∫u,Φ u*T u:=by rw[<-dv];congr 1;ext u;ring
 rw[Ws,q,NP] at Q;apply Q.trans;rw[qT,qe,bM,en,jH w];apply jJ
 ·apply ja
  let b:=Jb z A w g r e Φ k₁;simpa[ks] using kw b (qt w.le t)
 ·let hH:=Ep z A B (λ_=>(0:W)) (by intro i;simp)
   (y:=y) (by omega) e Rb F
  let b:=Jg Φ B j k₂ g
  calc
   _<=e5 R y*((∫u,‖u‖^k₂*‖Φ u*eD B u‖)/U^k₂):=kv hH b (qa _) (ef _).le
   _=_:=by ring
def gX(b:Z)(L:O):Z:=⌊L^b⌋₊
def jD(b:Z):O:=(4*(b:O))⁻¹
lemma xP{b:Z}(x:0<b):0<jD b:=by unfold jD;positivity
lemma rG{b:Z}(x:0<b):bf (gX b) bg bg:=uG.comp (tendsto_pow_atTop (by omega:b≠0))
lemma Ot(C:O){L:O}(x:0<L):C*(1+h3 L)/L=C*(L^(-1:O)+L^(-(1/2):O)):=by
 let y:L^(1/2:O)/L=L^(-(1/2):O):=by
  calc
   _=L^(1/2:O)/L^(1:O):=by rw[ew]
   _=L^((1/2:O)-1):=(h0 x _ _).symm
   _=_:=by norm_num
 rw[h4,O.rpow_neg_one,<-y];ring
lemma Nv(C:O):bf (λL:O=>C*(1+h3 L)/L) bg (𝓝 0):=by
 have z:=Ex (by norm_num:(0:O)<1);have y:=Ex (by norm_num:(0:O)<1/2);have x:=(z.add y).const_mul C;simp only[ji,qD] at x;apply x.congr'
 filter_upwards[zB (0:O)] with L u
 exact(Ot C u).symm
lemma Nw(C:O){L:O}(x:0<L):(C*(1+h3 L)/L)/(L^(-(1/4):O)) =C*(L^(-(3/4):O)+L^(-(1/4):O)):=by
 rw[Ot C x,ku,Ji,<- h0 x,<- h0 x];norm_num
lemma Cd(C:O):∀ᶠ L:O in bg,C*(1+h3 L)/L<=L^(-(1/4):O):=by
 have u:=Ex (by norm_num:(0:O)<3/4);have z:=Ex (by norm_num:(0:O)<1/4);have y:=(u.add z).const_mul C;simp only[ji,qD] at y
 filter_upwards[y.eventually_lt_const uK,zB (0:O)] with L h x
 apply(jy (ez x _)).mp;rw[Nw C x];exact h.le
lemma Ny{b:Z}(x:0<b){L:O}(v:1<=L):L^(-(1/4):O)<=(gX b L:O)^(-jD b):=by
 let z:1<=L^b:=qm v;let w:0<(gX b L:O):=by have:1<=gX b L:=(Nat.one_le_floor_iff _).mpr z;exact_mod_cast(show 0<gX b L by omega)
 let y:(gX b L:O)<=L^b:=eL (by positivity);let j:(b:O)≠0:=mod_cast x.ne'
 let u:(b:O)*(-jD b)=-(1/4:O):=by unfold jD;field_simp
 calc
  _=L^((b:O)*(-jD b)):=by rw[u]
  _=(L^b)^(-jD b):=by rw[O.rpow_mul (by linarith),et]
  _<=_:=es w y (by have:=xP x;linarith)
lemma D4{b:Z}(y:0<b)(C:O){z:O}(x:0<z):∀ᶠ L:O in bg,0<L/\2<=gX b L/\C*(1+h3 L)/L<z/\C*(1+h3 L)/L<=(gX b L:O)^(-jD b):=by
 filter_upwards[bh (1:O),(rG y).eventually (bh 2),(Nv C).eventually_lt_const x,Cd C] with L v w Yc u
 exact⟨by linarith,w,Yc,u.trans (Ny y v)⟩
lemma E4(a:Z->O) (x:bf (λy:Z=>a y/(y:O)) bg (𝓝 0)):∀ᶠ y:Z in bg,a y<=y:=by
 filter_upwards[x.eventually_lt_const uK,bh 1] with y h z
 exact((jy (mod_cast z:0<(y:O))).mp h.le)
lemma wD(a:Z->O) (z:bf (λy:Z=>a y/(y:O)) bg (𝓝 0)){b:Z}(u:0<b):∀ᶠ L:O in bg,a (gX b L)<=L^b:=by
 filter_upwards[(rG u).eventually (E4 a z),bh (0:O)] with L h x
 exact h.trans (eL (qt x b))
lemma Qk{L:O}(x:0<=L)(n:Z):(h3 L)^(2*n)=L^n:=by rw[Bt,h1 x]
lemma Nz{L x I:O}(y:0<L)(z:0<=I)(R t:Z) (u:x<=((3/2:O)*L)^(2*R)):L^t*(x/(h3 L)^(2*(2*R+t+1)))*I<=((3/2:O)^(2*R)*I)/L:=by
 rw[Qk y.le]
 calc
  _<=L^t*((((3/2:O)*L)^(2*R))/L^(2*R+t+1))*I:=by gcongr
  _=_:=by rw[q3,Em,Em,pow_one];field_simp
lemma NA{L x I:O}(y:0<L)(z:0<=I)(b:Z) (u:x<=L^b):x*I/(h3 L)^(2*(b+1))<=I/L:=by
 rw[Qk y.le]
 calc
  _<=L^b*I/L^(b+1):=by gcongr
  _=_:=by rw[qy];field_simp
lemma mo{x:Type*}[Y x](Φ:Zu (hG O x) W)(B:N (N x)) (l:∀S∈B,(fP S))(R t b:Z)(Rb:B.card<=R)(v:0<b) (H:(∑S∈B,(-1:D)^S.card)= -(t:D)):∃E:O->O,bf E bg (𝓝 0)/\∀ᶠ L:O in bg,∀ δ:Z,δ<=1->∀A:Z->N (N x),
  (∀p:zq,∀S∈A p,(fP S))->(∀p:zq,(A p).card<=R)->(∀p:zq,gX b L<(p:Z)->A p=B)->‖(L:W)^t*(∫u,Φ u*(∑' d:cZ A,aZ δ d.val (f6 L u))) -g5 δ A B (λ_=>0)*dD Φ B‖<=E L:=by
 obtain⟨c,M,U,j,Vg⟩:=wW;obtain⟨L₀,T,K⟩:=A9;let I₁:O:=(3/2:O)^(2*R)*(∫u,‖u‖^(2*(2*R+t+1))*‖Φ u‖);let I₂:O:=∫u,‖u‖^(2*(b+1))*‖Φ u*eD B u‖
 let E:O->O:=λL=>lK Φ B*kq R c (jD b) (gX b L)+I₁/L+I₂/L
 refine⟨E,?_,?_⟩
 ·let SH:=((Lj R c (xP v)).comp
   (rG v)).const_mul (lK Φ B)
  let r:bf (λL:O=>I₁/L) bg (𝓝 0):=uE.div_atTop tendsto_id
  let e:bf (λL:O=>I₂/L) bg (𝓝 0):=uE.div_atTop tendsto_id;simpa[qD,ji,dr,E] using(SH.add r).add e
 ·let i:bf (λy:Z=>e5 R y/(y:O)) bg (𝓝 0):=by
   simpa[ew] using nZ R uK
  filter_upwards[D4 v (dp x:O) j,wD (e5 R) i v,bh L₀] with L TQ SI Xx
  intro δ w A a Q q;obtain⟨z,F,oA,SZ⟩:=TQ
  let g:=Vg w A B a Q l Rb F q Φ H z (O.sqrt_pos.mpr z) oA SZ (2*(2*R+t+1)) (2*(b+1))
  apply g.trans;apply jJ
  ·apply ja
   exact Nz z (dw (λ_=>by positivity)) R t (K L Xx R)
  ·exact NA z (dw (λ_=>by positivity)) b SI
section S5
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*}[hS V][hJ O V]
 [hI O V] [hO V] [h8 V]
def cO(x:V→L[O] O)(m u:V):W:=(x m:W)+QS*(ka O u m:W)
omit [hI O V] [hO V] [h8 V] in
@[simp] lemma Er (ℓ:V→L[O] O) (m u:V):(cO ℓ m u).re=ℓ m:=by simp[cO]
def jt{x:Type*}[Y x](m:x->V)(y:x->O):V:=∑i,y i • m i
def c9(x:Type*)[Y x]:Measure (x->O):=Measure.pi (λ_:x=>z2.restrict (Ioi 0))
instance {x:Type*}[Y x]:SigmaFinite (c9 x):=by
 unfold c9
 infer_instance
lemma jh(x:Type*)[Y x]:c9 x=z2.restrict (hW.pi univ (λ_:x=>Ioi (0:O))):=by
 rw[volume_pi,Measure.restrict_pi_pi];rfl
omit [hI O V] [hO V] [h8 V] in
lemma ND{z:Type*}[Y z](x:V→L[O] O) (m:z->V)(u:V)(y:z->O):(∏i,bG (-cO x (m i) u*(y i:W)))=bG (-(x (jt m y):W)-QS*(ka O u (jt m y):W)):=by
 rw[<-J1];congr 1;simp only[jt,FE,WY,u2,inner_sum,inner_smul_right,bb,bQ];rw[<-FQ,dE,<-dk];apply dU rfl;intro i _;unfold cO;ring
omit [hI O V] [hO V] [h8 V] in
lemma Lm{z:Type*}[Y z](x:V→L[O] O) (m:z->V)(u:V)(y:z->O):‖∏i,bG (-cO x (m i) u*(y i:W))‖=∏i,eY (-x (m i)*y i):=by
 rw[Bs];apply zk rfl;intro i _;simp[bK,cO]
omit [hI O V] [hO V] [h8 V] in
lemma E5{z:Type*}[Y z](x:V→L[O] O)(m:z->V)(v:∀i,0<x (m i))(u:V):(∫y,∏i,bG (-cO x (m i) u*(y i:W))
  ∂c9 z)=∏i,(cO x (m i) u)⁻¹:=by
 rw[c9,integral_fintype_prod_eq_prod (λi (y:O)=>bG (-cO x (m i) u*(y:W)))]
 apply zk rfl;intro i _
 simpa using integral_exp_mul_complex_Ioi (a:=-cO x (m i) u) (by simp[v i]) 0
lemma wX{u:Type*}[Y u](Ψ:Zu V W)(x:V→L[O] O)(m:u->V)(j:∀i,0<x (m i)):ds (λz:V×(u->O)=>Ψ z.1*∏i,bG (-cO x (m i) z.1*(z.2 i:W)))
  (z2.prod (c9 u)):=by
 let w:ds (λy:u->O=>∏i,eY (-x (m i)*y i))
  (c9 u):=by
  exact ds.fintype_prod (f:=λi y=>eY (-x (m i)*y)) (μ:=λ_=>z2.restrict (Ioi 0)) (λi=>integrableOn_exp_mul_Ioi (by linarith[j i]) 0)
 let v:=(Ψ.integrable (μ:=z2)).norm.mul_prod w;apply v.mono'
 ·apply h9.aestronglyMeasurable
  apply h9.mul (Ψ.continuous.comp continuous_fst);apply NE;intro i _;unfold cO;fun_prop
 ·filter_upwards[] with z
  rw[qT,Lm]
lemma wI{z:Type*}[Y z](Ψ:Zu V W)(x:V→L[O] O)(m:z->V)(v:∀i,0<x (m i)):(∫u:V,Ψ u*(∏i,(cO x (m i) u)⁻¹))=∫y,(∫u:V,Ψ u*bG (-(x (jt m y):W)-QS*(ka O u (jt m y):W)))
   ∂c9 z:=by
 calc
  _=∫u:V,∫y,Ψ u*(∏i,bG (-cO x (m i) u*(y i:W)))
   ∂c9 z:=by
   apply du
   filter_upwards[] with u
   rw[dv,E5 x m v]
  _=∫y,(∫u:V,Ψ u*(∏i,bG (-cO x (m i) u*(y i:W))))
   ∂c9 z:=integral_integral_swap (wX Ψ x m v)
  _=_:=by simp only[ND]
lemma D5{z:Type*}[Y z](x:V→L[O] O)(F:V->W)(w:Zc F)(v:G O ∞ F) (m:z->V)(j:∀i,0<x (m i)):(∫u:V,bU x F w v u*(∏i,(cO x (m i) u)⁻¹))=∫y,F (jt m y) ∂c9 z:=by
 rw[wI _ x m j];simp[qv]
lemma pD{w:Type*}[Y w](x:V→L[O] O)(ms:Q9 V)(F:V->W) (v:Zc F)(z:G O ∞ F) (m:w->V)(j:∀i,0<x (m i)):(∫u:V,bU x F v z u *(ms.map (λm=>cO x m u)).prod *(∏i,(cO x (m i) u)⁻¹))=∫y,dL ms F (jt m y) ∂c9 w:=by
 rw[<-D5 x (dL ms F) (k3 ms F v) (lB ms F z) m j]
 apply du
 filter_upwards[] with u
 rw[qL x ms F v z u];simp[cO,kt (bU x F v z u)]
end S5
lemma Mw{z:Type*}(S:N z)(u:S.card<=2)(w:z->W):oX S w=(∏i∈S,w i)*if S.card=2 then (∑i∈S,w i)⁻¹ else 1:=by
 have x:S.card=0∨S.card=1∨S.card=2:=by omega
 rcases x with x|x|x
 ·have v:S=∅:=N.card_eq_zero.mp x
  subst S;simp[oX,jc]
 ·obtain⟨i,rfl⟩:=N.card_eq_one.mp x
  simp[Oq]
 ·obtain⟨i,j,y,rfl⟩:=N.card_eq_two.mp x
  simp[RW y,y,jq]
lemma u7{x y:Type*}[Y x](b:x->y)(R:N y)(u:∀i,b i∈R) (z:∀r∈R,(dn.filter λi=>b i=r).card<=2)(w:x->W):gJ (cP b R) w =
  (∏i,w i)*(∏r∈R.filter (λr=>(dn.filter λi=>b i=r).card=2),(∑i∈dn.filter (λi=>b i=r),w i)⁻¹):=by
 rw[Qz]
 calc
  _=∏r∈R,(∏i∈dn.filter (λi=>b i=r),w i)*(if (dn.filter (λi=>b i=r)).card=2 then
    (∑i∈dn.filter (λi=>b i=r),w i)⁻¹ else 1):=by
   apply zk rfl;intro r v;exact Mw _ (z r v) w
  _=_:=by rw[AT,N.prod_fiberwise_of_maps_to (λi _=>u i)];congr 1;exact(U5 ..).symm
section Ou
variable {V:Type*}[hS V][hJ O V]
 [hI O V] [hO V] [h8 V]
def e9(x:Type*)[Y x]:Q9 (hG O x):=by
 exact dn.toList.map (λi=>pl i (1:O))
def j3{y x:Type*}[Y y](b:y->x)(R:N x):N x:=by
 exact R.filter (λr=>(dn.filter (λi=>b i=r)).card=2)
def ow{x y:Type*}[Y x](b:x->y)(r:y):hG O x:=by
 exact ∑i∈dn.filter (λi=>b i=r),pl i (1:O)
@[simp] lemma Gv {ι:Type*} [Y ι]
 (i:ι) (u:hG O ι):cO (aR ι) (pl i (1:O)) u =cV (u i):=by
 simp[cO,cV,oq,pm]
omit [hI O V] [hO V] [h8 V] in
lemma Pv{y:Type*}(x:V→L[O] O)(S:N y) (m:y->V)(u:V):cO x (∑i∈S,m i) u=∑i∈S,cO x (m i) u:=by
 simp[cO,FE,inner_sum,bb,dE,dP]
@[simp] lemma u9 {ι α:Type*} [Y ι]
 (b:ι->α) (r:α) (u:hG O ι):cO (aR ι) (ow b r) u=∑i∈dn.filter (λi=>b i=r),cV (u i):=by
 simp[ow,Pv]
@[simp] lemma lD {ι:Type*} [Y ι]
 (u:hG O ι):((e9 ι).map (λm=>cO (aR ι) m u)).prod=∏i,cV (u i):=by
 simp[e9,Un,dr]
lemma RD{x y:Type*}[Y x](b:x->y)(R:N y)(r:j3 b R):0<aR x (ow b r.val):=by
 have z:(dn.filter (λi=>b i=r.val)).card=2:=(d0.mp r.property).2
 have h:=jk bc (u9 b r.val (0:hG O x));simp only[Er,zd,Qj,dX] at h;rw[h,z];norm_num
lemma Jj{x z:Type*}[Y x](b:x->z)(R:N z)(t:∀i,b i∈R) (j:∀r∈R,(dn.filter λi=>b i=r).card<=2) (F:hG O x->W)(w:Zc F)(v:G O ∞ F):dD (bU (aR x) F w v) (cP b R)=∫y,dL (e9 x) F (jt (λr:j3 b R=>ow b r.val) y)
    ∂c9 (j3 b R):=by
 rw[<-pD (aR x) (e9 x)
  F w v (λr:j3 b R=>ow b r.val) (RD b R)]
 unfold dD;apply du
 filter_upwards[] with u
 rw[eD,u7 b R t j,lD];simp only[u9]
 have e:=FS (s:=j3 b R) (f:=λr:z=>(∑i∈dn.filter (λi=>b i=r),cV (u i))⁻¹)
 rw[e,ks];rfl
end Ou
lemma Dr{x:Type*}[Y x](b:x->D):∀S∈dM b,(fP S):=by
 intro S y;exact((n8 b (dn.image b) S).mp y).1
lemma NR{x:Type*}[Y x](b:x->D)(p:Z):∀S∈gP b p,(fP S):=by
 intro S y;exact((n8 _ _ S).mp y).1
lemma E9{x:Type*}[Y x](b:x->D)(p:Z)(a:D):∀S∈d6 b p a,(fP S):=by
 intro S y;exact((m8 b p a S).mp y).1
lemma Pw{x:Type*}[Y x](b:x->D):(∑S∈dM b,(-1:D)^S.card)= -((dn.image b).card:D):=by
 apply oc;intro r z;obtain⟨i,_,y⟩:=d1.mp z;exact⟨i,y⟩
lemma qX{y:Type*}[Y y](F:hG O y->W)(w:Zc F)(v:G O ∞ F) (B:N (N y))(q:∀S∈B,(fP S))(t z:Z)(e:0<z) (A:(∑S∈B,(-1:D)^S.card)= -(t:D)):∃E:O->O,bf E bg (𝓝 0)/\∀ᶠ L:O in bg,∀b:y->D,dM b=B->∀x:Z,
  (∀i,(b i).natAbs<=x)->2*x<=gX z L->‖(L:W)^t*lG 0 (gP b) L F -(g9 (dn.image b):W)*dD (bU (aR y) F w v) B‖<=E L:=by
 obtain⟨E,l,u⟩:=mo (bU (aR y) F w v) B q (2^dp y) t z (oL B) e A
 refine⟨E,l,?_⟩
 filter_upwards[u,zB (0:O)] with L u Q
 intro b j x a d
 let r:=λp:zq=>NR b p;let c:=λp:zq=>oL (gP b p);let g:∀p:zq,gX z L<(p:Z)->gP b p=B:=by intro p R;exact(Dh b a (d.trans_lt R)).trans j
 let h:=u 0 (by omega) (gP b) r c g;rw[<-r9 (by omega) (gP b) Q r c F w v] at h;rw[<-j,J4] at h;simpa[j] using h
lemma rW{y:Type*}[Y y](F:hG O y->W)(w:Zc F)(v:G O ∞ F) (B:N (N y))(l:∀S∈B,(fP S))(t z:Z)(e:0<z) (K:(∑S∈B,(-1:D)^S.card)= -(t:D)):∃E:O->O,bf E bg (𝓝 0)/\∀ᶠ L:O in bg,∀b:y->D,dM b=B->∀a:D,
  (∀i,b i≠a)->∀x:Z,(∀i,(b i).natAbs<=x)->a.natAbs<=x->2*x<=gX z L->‖(L:W)^t*lG 1 (λp=>d6 b p a) L F -(g9 (Y6 a (dn.image b)):W)*dD (bU (aR y) F w v) B‖<=E L:=by
 obtain⟨E,R,u⟩:=mo (bU (aR y) F w v) B l (2^dp y) t z (oL B) e K
 refine⟨E,R,?_⟩
 filter_upwards[u,zB (0:O)] with L u A
 intro b j a d x Q UO g;let r:=λp:zq=>E9 b p a
 let c:=λp:zq=>oL (d6 b p a);let q:∀p:zq,gX z L<(p:Z)->d6 b p a=B:=by intro p H;exact(v9 b a d Q UO (g.trans_lt H)).trans j
 let h:=u 1 (by omega) (λp=>d6 b p a) r c q
 rw[<-r9 (by omega) (λp=>d6 b p a)
  A r c F w v] at h
 rw[<-j,Mr b a d] at h;simpa[j] using h
lemma wY{n:Z} (F:(o (n+1)->O)->O)(Z9:O) (i7:0<=Z9)(qG:Z9<1)(cD:eo F Z9) (e:Zc (λv:hG O (o (n+1))=>(F (fQ v):W))) (j:G O ∞ (λv:hG O (o (n+1))=>(F (fQ v):W))) (M:O)(H:0<=M)(a:∀v,(∀i,0<=v i)->|F v|<=M)
 (B:N (N (o (n+1))))(l:∀S∈B,(fP S))(t u:Z)(z:0<u)(U:(∑S∈B,(-1:D)^S.card)= -(t:D)):∃E:Z->O,bf E bg (𝓝 0)/\∀ᶠ X:Z in bg,∀b:o (n+1)->Z,dM (λi=>(b i:D))=B->∀x:Z,(∀i,b i<=x)->2*x<=gX u (P X)->
  ‖(P X:W)^t*(Zk X (λm=>aO X F m b):W) -(g9 (dn.image λi=>(b i:D)):W)*dD (bU (aR (o (n+1)))
     (λv=>(F (fQ v):W)) e j) B‖<=E X:=by
 obtain⟨E,R,S6⟩:=qX (λv:hG O (o (n+1))=>(F (fQ v):W)) e j B l t u z U
 let err:O->O:=λL=>(2*M*(1+Z9)^n)*L^(n+t)*eY (-(1-Z9)*L)
 have q:bf err bg (𝓝 0):=by
  have h:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n+t:Z) (1-Z9) (by linarith)).const_mul (2*M*(1+Z9)^n)
  simpa only[et,qD,ks,err] using h
 have y:bf (λX:Z=>P (X:O)) bg bg:=h5.comp uF
 refine⟨λX=>err (P X)+E (P X),?_,?_⟩
 ·simpa only[dr,ji] using(q.comp y).add (R.comp y)
 filter_upwards[y.eventually S6,bh 2,y.eventually (bh (1:O))] with X Wt r A
 intro b K x Q c;have d:∀i,((b i:D)).natAbs<=x:=by simpa only[Dy] using Q
 have w:=Wt (λi=>(b i:D)) K x d c;rw[vI r cD b] at w
 have g:‖(P X:W)^t*(Zk X (λm=>aO X F m b):W)-(P X:W)^t*(kT X F Z9 b:W)‖<=err (P X):=by
  rw[<-q4,<-ba,qT,qe,bM,bM,en,en,j1 (by linarith:0<=P X)]
  have T:=kw (vE r A i7 cD H a b) (qt (by linarith:0<=P X) t)
  convert T using 1
  all_goals first | rfl | (simp only[err,Em];ring)
 apply kl ?_ (jJ g w)
 simpa only[jp] using(NF ((P X:W)^t*(Zk X (λm=>aO X F m b):W)) ((P X:W)^t*(kT X F Z9 b:W)) _)
lemma zV(k6:dQ){n:Z} (F:(o n->O)->O)(Z9:O) (i7:0<=Z9)(jZ:Z9<1/2)(cD:eo F Z9) (c:Zc (λv:hG O (o n)=>(F (fQ v):W))) (e:G O ∞ (λv:hG O (o n)=>(F (fQ v):W))) (M:O)(hM:0<=M)(U:∀v,(∀i,0<=v i)->|F v|<=M)
 (B:N (N (o n)))(hB:∀S∈B,(fP S))(t w:Z)(u:0<w)(ht:(∑S∈B,(-1:D)^S.card)= -(t:D))(H:Z->Z){D₀ B₀:O}(Q:0<D₀)(hH:∀ᶠ X:Z in bg,(H X:O)<=D₀*(P (X:O))^B₀):∃E:Z->O,bf E bg (𝓝 0)/\∀ᶠ X:Z in bg,∀b:o n->Z,
  dM (λi=>(b i:D))=B->∀a:Z,a<=H X->(∀i,b i≠a)->∀x:Z,(∀i,b i<=x)->a<=x->2*x<=gX w (P X)->‖(P X:W)^t*(Zk X (λm=>aO X F m b*Zg (m+a)):W) -(g9 (Y6 (a:D) (dn.image λi=>(b i:D))):W)*dD (bU (aR (o n))
     (λv=>(F (fQ v):W)) c e) B‖<=E X:=by
 obtain⟨E,hE,S6⟩:=rW (λv:hG O (o n)=>(F (fQ v):W)) c e B hB t w u ht
 let err:Z->O:=λX=>M*(kV (2^n) X (H X) (jf Z9 X)/X)*(P (X:O))^t
 let K:bf err bg (𝓝 0):=by let h:=(IL k6 (2^n) H i7 jZ Q hH t).const_mul M;simpa[qD,ks,err] using h
 let r:bf (λX:Z=>P (X:O)) bg bg:=h5.comp uF
 refine⟨λX=>err X+E (P X),?_,?_⟩
 ·simpa[dr,ji] using K.add (hE.comp r)
 filter_upwards[r.eventually S6,bh 2] with X Wt y
 intro b hb a R ha x hD UO d;let g:∀i,((b i:D)).natAbs<=x:=by simpa[Dy] using hD
 let l:∀i,(b i:D)≠(a:D):=λi z=>ha i (mod_cast z)
 let j:=Wt (λi=>(b i:D)) hb a l x g (by simpa[Dy] using UO) d
 rw[wT y cD b a] at j;let T:(0:O)<X:=mod_cast(by omega:0<X)
 let hY:⌊eY (Z9*P (X:O))⌋₊ = jf Z9 X:=by unfold jf;rw[er T,kt Z9]
 let z:=LY y R (by linarith:Z9<=1) cD hM U b;rw[hY] at z
 let A:|Zk X (λm=>aO X F m b*Zg (m+a))-lU X F Z9 b a|<=M/X*kV (2^n) X (H X) (jf Z9 X):=by
  simpa[kV,eG] using z
 let q:‖(P X:W)^t*(Zk X (λm=>aO X F m b*Zg (m+a)):W)-(P X:W)^t*(lU X F Z9 b a:W)‖<=err X:=by
  rw[<-q4,<-ba,qT,qe,bM,bM,en,en,j1 (b9 y).le]
  let hh:=kw A (qt (b9 y).le t);convert hh using 1
  all_goals first | rfl | (simp[err];ring)
 apply kl ?_ (jJ q j)
 simpa[jp] using(NF ((P X:W)^t*(Zk X (λm=>aO X F m b*Zg (m+a)):W)) ((P X:W)^t*(lU X F Z9 b a:W)) _)
def pH{y:Type*}[Y y](T:O):hW (hG O y):={x | ∀i,-T<=x i/\x i<=0}
lemma oO{ι:Type*}[Y ι](T:O):Us (pH (y:=ι) T):=by
 have h:=(isCompact_univ_pi (λ_:ι=>ke (a:=-T) (b:=(0:O)))).image (Ac.homeomorph 2 (λ_:ι=>O)).symm.continuous
 convert h using 1;ext x;constructor
 ·intro z
  refine⟨(fQ x),?_,?_⟩
  ·simpa only[pH,KM,ĵ,BC,Tl,ĳ] using z
  ·rfl
 ·rintro⟨y,u,rfl⟩
  change ∀i,-T<=y i/\y i<=0;simpa only[ĵ,BC,Tl,ĳ] using u
def jW{x:Type*}[Y x](T:O):hG O x->O:=(pH T).indicator (λ_=>1)
lemma BK{ι:Type*}[Y ι](T:O):Zc (jW (x:=ι) T):=by
 apply(oO T).of_isClosed_subset Ht;apply jj _ (oO T).isClosed;exact hW.support_indicator_subset
lemma mC{ι:Type*}[Y ι](T:O):ds (jW (x:=ι) T):=by
 apply(integrable_indicator_iff (oO T).measurableSet).mpr;exact jn.continuousOn.integrableOn_compact (oO T)
end
section
def jU{x:Type*}[Y x](T:O)(f:hG O x->O):hG O x->O:=jW T ⋆[Yu.mul O O,z2] f
lemma Gw{x:Type*}[Y x](T:O)(f:hG O x->O)(y:Zc f):Zc (jU T f):=Zc.convolution (Yu.mul O O) (BK T) y
lemma Jk{x:Type*}[Y x](T:O)(f:hG O x->O)(z:Zc f) (y:G O ∞ f):G O ∞ (jU T f):=z.contDiff_convolution_right _ (mC T).locallyIntegrable y
def Fd{x:Type*}[Y x](f:hG O x->O)(v:hG O x):O:=∫y in {y | ∀i,v i<=y i},f y
lemma Ln{x:Type*}[Y x](T:O)(f:hG O x->O) (w:∀y,f y≠0->∀i,y i<=T) (v:hG O x)(e:∀i,0<=v i):jU T f v=Fd f v:=by
 let j:J8x {y:hG O x | ∀i,v i<=y i}:=by rw[č];exact(Hu λi=>Hv (jn (y:=v i)) (f3 2 (λ_:x=>O) i)).measurableSet
 unfold jU Fd;rw[convolution_def]
 change(∫t,jW T t*f (v-t))=_;rw[<-integral_sub_left_eq_self (λt=>jW T t*f (v-t)) z2 v];rw[<-zM j];apply du
 filter_upwards[] with y
 simp[T7];by_cases u:f y=0
 ·simp[ī,u]
 ·by_cases z:∀i,v i<=y i
  ·rw[Av (s:={y:hG O x | ∀i,v i<=y i}) z]
   let Py:v-y∈pH T:=by intro i;change -T<=v i-y i/\v i-y i<=0;constructor <;> linarith[w y u i,e i,z i]
   simp[jW,Av Py]
  ·rw[At (s:={y:hG O x | ∀i,v i<=y i}) z]
   let Py:v-y∉pH T:=by intro h;apply z;intro i;have:=(h i).2;change v i-y i<=0 at this;linarith
   simp[jW,At Py]
section RG
variable {V Vxb:Type*}[hS V][hU O V]
 [hS Vxb] [hU O Vxb]
def d7(ms:Q9 V)(F:V->W):V->W:=ms.foldr (λm H v=>-QJ O H v m) F
lemma nJ(ms:Q9 V)(F:V->W)(x:G O ∞ F):G O ∞ (d7 ms F):=by
 induction ms with
 | nil=>exact x
 | cons m ms ih=>
  exact(ih.fderiv_right (by simp)).clm_apply jm |>.neg
lemma qV(ms:Q9 V)(F:V->W)(x:Zc F):Zc (d7 ms F):=by
 induction ms with
 | nil=>exact x
 | cons m ms ih=>exact(ih.fderiv_apply O m).neg
lemma rH(ms:Q9 V)(F:Vxb->W) (u:G O ∞ F)(A:V→L[O] Vxb)(c:Vxb):d7 ms (λv=>F (c+A v)) =λv=>d7 (ms.map A) F (c+A v):=by
 induction ms with
 | nil=>rfl
 | cons m ms ih=>
  let w:=nJ (ms.map A) F u;have z (v:V):HasFDerivAt (λv=>c+A v) A v:=by simpa using(A.hasFDerivAt (x:=v)).const_add c
  ext v;change -QJ O (d7 ms (λv=>F (c+A v))) v m=_
  rw[ih];let y:=((w.differentiable (by simp) (c+A v)).hasFDerivAt.comp v (z v)).fderiv;simp[dr] at y;rw[y];rfl
lemma Ds(ms:Q9 V)(F:V->W):uI (d7 ms F)⊆uI F:=by
 induction ms with
 | nil=>exact hW.Subset.rfl
 | cons m ms ih=>
  change uI (λv=>- QJ O (d7 ms F) v m)⊆_
  change uI (-(λv=>QJ O (d7 ms F) v m))⊆_;rw[tsupport_neg];exact(tsupport_fderiv_apply_subset O m).trans ih
end RG
def pI(n:Z):(o n->O)→L[O] (o (n+1)->O):=
 let A:(o n->O)→ₗ[O] (o (n+1)->O):=
  {toFun:=λx=>w6 0 x
   map_add':=by intros;ext i;cases i using wd <;> simp
   map_smul':=by intros;ext i;cases i using wd <;> simp}
 A.toContinuousLinearMap
@[simp] lemma UZ (n:Z) (x:o n->O):pI n x=w6 0 x:=rfl
def jX(n:Z):Q9 (o n->O):=(Ĩ n).map (λi=>Pi.single i 1)
lemma QD(n:Z)(i:o n):pI n (Pi.single i 1)=Pi.single i.succ 1:=by
 ext j;cases j using wd with
 | zero=>simp
 | succ j=>simp[Pi.single_apply,o.succ_inj]
lemma Rd(n:Z):jX (n+1)=Pi.single 0 1::(jX n).map (pI n):=by
 simp only[jX,Q9.finRange_succ,ħ,Un];congr 1;apply Q9.map_congr_left;intro i _;exact(QD n i).symm
lemma Dt{n:Z}(a:O)(x:o n->O):w6 a x=Pi.single 0 a+pI n x:=by
 ext i;cases i using wd <;> simp
lemma Lq(n:Z)(a:O):IsClosedEmbedding (λx:o n->O=>(w6 a x:o (n+1)->O)):=by
 let h:dq (pI n):=by intro x y z;ext i;have:=jl z i.succ;simpa using this
 let v:=Jf.isClosedEmbedding_of_injective (Jf.ker_eq_bot.mpr h)
 let u:=(Homeomorph.addLeft (Pi.single 0 a:o (n+1)->O)).isClosedEmbedding.comp v;convert u using 1;funext x;exact Dt a x
lemma D6(n:Z)(y:o n->O):IsClosedEmbedding (λa:O=>(w6 a y:o (n+1)->O)):=by
 let z:IsClosedEmbedding (λa:O=>a • (Pi.single 0 1:o (n+1)->O)):=isClosedEmbedding_smul_left (by intro h;have:=jl h 0;simp at this)
 let x:=(Homeomorph.addRight (w6 0 y:o (n+1)->O)).isClosedEmbedding.comp z;convert x using 1;ext a i;cases i using wd <;> simp
def iE{n:Z}(v:o n->O):Measure (o n->O):=Measure.pi (λi=>z2.restrict (Ioi (v i)))
instance {n:Z}(v:o n->O):SigmaFinite (iE v):=by
 unfold iE
 infer_instance
instance {n:Z}(v:o n->O):IsFiniteMeasureOnCompacts (iE v):=by
 unfold iE
 infer_instance
lemma Pz{n:Z}(v:o (n+1)->O) (f:(o (n+1)->O)->W)(t:ds f (iE v)):(∫x,f x ∂iE v)=∫y,(∫a in Ioi (v 0),f (w6 a y)) ∂iE (λi=>v i.succ):=by
 let e:=nM (λ_:o (n+1)=>O) 0
 have w:=measurePreserving_piFinSuccAbove (λi:o (n+1)=>z2.restrict (Ioi (v i))) 0
 have z:∀p:O×(o n->O),e.symm p=w6 p.1 p.2:=by intro p;simp[e,nG,wj]
 dsimp only[e] at z
 have j:ds (λp:O×(o n->O)=>f (w6 p.1 p.2))
  ((z2.restrict (Ioi (v 0))).prod (iE (λi=>v i.succ))):=by
  have u:=(w.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr t;simpa only[wk,z,dr,iE] using u
 calc
  _=∫p:O×(o n->O),f (w6 p.1 p.2)
   ∂((z2.restrict (Ioi (v 0))).prod (iE (λi=>v i.succ))):=by
   have u:=w.symm.integral_comp' f;simpa only[wk,z,iE] using u.symm
  _=_:=integral_prod_symm _ j
lemma Dv{n:Z}(a:O)(y:o n->O):w6 a y=a • (Pi.single 0 1:o (n+1)->O)+w6 0 y:=by
 ext i;cases i using wd <;> simp
lemma QE{n:Z}(y:o n->O)(a:O):HasDerivAt (λa=>(w6 a y:o (n+1)->O)) (Pi.single 0 1) a:=by
 let x:(λa:O=>(w6 a y:o (n+1)->O)) =λa=>a • (Pi.single 0 1:o (n+1)->O)+w6 0 y:=
  funext (λa=>Dv a y)
 rw[x]
 simpa using((hasDerivAt_id a).smul_const (Pi.single 0 1:o (n+1)->O)).add_const (w6 0 y)
lemma PN{n:Z}(y:o n->O):G O ∞ (λa=>(w6 a y:o (n+1)->O)):=by
 let x:(λa:O=>(w6 a y:o (n+1)->O)) =λa=>a • (Pi.single 0 1:o (n+1)->O)+w6 0 y:=
  funext (λa=>Dv a y)
 rw[x];fun_prop
lemma PW{n:Z}(a:O):G O ∞ (λy:o n->O=>(w6 a y:o (n+1)->O)):=by
 simp_rw[Dt];fun_prop
lemma Gz(n:Z)(F:(o n->O)->W) (j:Zc F)(w:G O ∞ F)(v:o n->O):(∫x,d7 (jX n) F x ∂iE v)=F v:=by
 induction n with
 | zero=>
  simp only[jX,Q9.finRange_zero,Q9.map_nil,d7,Q9.foldr_nil];unfold iE;rw[Measure.pi_of_empty (x:=v)];exact integral_dirac F v
 | succ n ih=>
  rw[Rd];let ms:=(jX n).map (pI n);let H:=d7 ms F;have Yd:Zc H:=qV ms F j;have e:G O ∞ H:=nJ ms F w
  have Tz:ds (d7 (Pi.single 0 1::ms) F) (iE v):=(nJ _ F w).continuous.integrable_of_hasCompactSupport (qV _ F j)
  rw[Pz v _ Tz]
  have u (y:o n->O):(∫a in Ioi (v 0),d7 (Pi.single 0 1::ms) F (w6 a y)) =H (w6 (v 0) y):=by
   have r:Zc (λa:O=>H (w6 a y)):=Yd.comp_isClosedEmbedding (D6 n y)
   have g:G O ∞ (λa:O=>H (w6 a y)):=e.comp (PN y)
   have c (a:O):deriv (λa:O=>H (w6 a y)) a =QJ O H (w6 a y) (Pi.single 0 1):=by
    exact((e.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a (QE y a)).deriv
   have t:(λa:O=>d7 (Pi.single 0 1::ms) F (w6 a y)) =λa=>-deriv (λa:O=>H (w6 a y)) a:=by
    funext a;rw[c];rfl
   rw[t,integral_neg,Zc.integral_Ioi_deriv_eq (g.of_le (by simp)) r,FG]
  simp_rw[u];let z:(o n->O)->W:=λy=>F (w6 (v 0) y);have Yf:Zc z:=j.comp_isClosedEmbedding (Lq n (v 0));have Yh:G O ∞ z:=w.comp (PW (v 0))
  have d:(λy:o n->O=>H (w6 (v 0) y))=d7 (jX n) z:=by
   have t:=rH (jX n) F w (pI n) (Pi.single 0 (v 0))
   simpa only[<-Dt] using t.symm
  rw[d,ih z Yf Yh (λi=>v i.succ)];dsimp only[z];congr 1;ext i;cases i using wd <;> rfl
def fD{x:Type*}[Y x](T:O)(F:hG O x->W):hG O x->W:=jW T ⋆[Yu.lsmul O O,z2] F
lemma yT{x:Type*}[Y x](T:O)(F:hG O x->W)(y:Zc F):Zc (fD T F):=Zc.convolution (Yu.lsmul O O) (BK T) y
lemma zW{x:Type*}[Y x](T:O)(F:hG O x->W)(z:Zc F) (y:G O ∞ F):G O ∞ (fD T F):=z.contDiff_convolution_right _ (mC T).locallyIntegrable y
lemma Ci{x:Type*}[Y x](T:O)(F:hG O x->W) (w:∀y,F y≠0->∀i,y i<=T) (v:hG O x)(e:∀i,0<=v i):fD T F v=∫y in {y | ∀i,v i<=y i},F y:=by
 let j:J8x {y:hG O x | ∀i,v i<=y i}:=by
  rw[č]
  exact(Hu λi=>Hv (jn (y:=v i)) (f3 2 (λ_:x=>O) i)).measurableSet
 unfold fD;rw[convolution_def]
 change(∫t,jW T t • F (v-t))=_;rw[<-integral_sub_left_eq_self (λt=>jW T t • F (v-t)) z2 v];rw[<-zM j];apply du
 filter_upwards[] with y
 simp[T7];by_cases u:F y=0
 ·simp[ī,u]
 ·by_cases z:∀i,v i<=y i
  ·rw[Av (s:={y:hG O x | ∀i,v i<=y i}) z]
   let Py:v-y∈pH T:=by intro i;change -T<=v i-y i/\v i-y i<=0;constructor <;> linarith[w y u i,e i,z i]
   simp[jW,Av Py]
  ·rw[At (s:={y:hG O x | ∀i,v i<=y i}) z]
   let Py:v-y∉pH T:=by intro h;apply z;intro i;have:=(h i).2;change v i-y i<=0 at this;linarith
   simp[jW,At Py]
lemma GO{x:Type*}[Y x](T:O)(ms:Q9 (hG O x))(F:hG O x->W) (w:Zc F)(u:G O ∞ F):dL ms (fD T F) =fD T (dL ms F):=by
 induction ms with
 | nil=>rfl
 | cons m ms ih=>
  ext v;change -QJ O (dL ms (fD T F)) v m=_;rw[ih];let y:=k3 ms F w;let z:=lB ms F u;unfold fD
  rw[(y.hasFDerivAt_convolution_right (Yu.lsmul O O) (mC T).locallyIntegrable (z.of_le (by simp)) v).fderiv]
  rw[convolution_precompR_apply _ (mC T).locallyIntegrable (y.fderiv O) (z.continuous_fderiv (by simp))]
  simp[convolution_def,Yu.lsmul_apply,dL,Q9.foldr_cons,smul_neg,integral_neg]
def iG(n:Z):Q9 (hG O (o n)):=(jX n).map (pj (o n) O).symm
lemma yW(n:Z)(F:hG O (o n)->W) (w:Zc F)(z:G O ∞ F)(v:hG O (o n)):(∫x in {x | ∀i,v i<=x i},dL (iG n) F x)=F v:=by
 let e:=(pj (o n) O).symm;let j:Zc (λx=>F (e x)):=w.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
 let r:G O ∞ (λx=>F (e x)):=z.comp e.contDiff
 let Wv:=Gz n (λx=>F (e x)) j r (fQ v);let y:=rH (jX n) F z e.toContinuousLinearMap 0;simp[uJ] at y
 let u:iE (fQ v)=z2.restrict (Ici (fQ v)):=by unfold iE;rw[<-Measure.restrict_pi_pi];exact Measure.restrict_congr_set (Measure.univ_pi_Ioi_ae_eq_Ici (μ:=λ_=>z2))
 change d7 (jX n) (λx=>F (e x)) =λx=>dL (iG n) F (e x) at y
 rw[u,y] at Wv
 let t:=(Ac.volume_preserving_toLp (o n)).setIntegral_preimage_emb (nO 2 (o n->O)).measurableEmbedding (dL (iG n) F) {x | ∀i,v i<=x i}
 convert t.symm.trans Wv using 1;exact jk F (by simp[e])
@[simp] lemma zX (n:Z) (u:hG O (o n)):((iG n).map (λm=>cO (aR (o n)) m u)).prod=∏i,cV (u i):=by
 simp[iG,jX,Un];change((Ĩ n).map (λi=>cO (aR (o n)) (pl i (1:O)) u)).prod=_
 rw[<-o.prod_univ_def];apply zk rfl;intro i _;convert Gv i u using 1;congr 2;exact Ng.elim _ _
lemma yZ(n:Z)(F:hG O (o n)->W) (y:Zc F)(x:G O ∞ F):dL (e9 (o n)) F =dL (iG n) F:=by
 ext v
 rw[<-oH (aR (o n)) (e9 (o n)) F y x v,<-oH (aR (o n)) (iG n) F y x v]
 apply du
 filter_upwards[] with u
 change bU _ F y x u *((e9 (o n)).map (λm=>cO _ m u)).prod*_ =bU _ F y x u *((iG n).map (λm=>cO _ m u)).prod*_
 rw[lD,zX]
lemma tZ(n:Z)(T:O) (F:hG O (o n)->W)(x:Zc F) (z:G O ∞ F)(u:∀y∈uI F,∀i,y i<=T) (v:hG O (o n))(w:∀i,0<=v i):dL (e9 (o n)) (fD T F) v =F v:=by
 rw[yZ n _ (yT T F x) (zW T F x z),GO T _ F x z]
 rw[Ci T _ _ v w]
 ·exact yW n F x z v
 ·intro y j i
  exact u y (Ds (iG n) F (YO _ j)) i
lemma zY{x:Type*}[Y x](T:O)(f:hG O x->O):fD T (λy=>(f y:W)) =λv=>(jU T f v:W):=by
 ext v;simp[fD,jU,convolution_def,Yu.lsmul_apply,Yu.mul_apply',be,<-bQ,WA]
def aE{n:Z}(x:O)(f:(o n->O)->O):(o n->O)->O:=λv=>jU x (λy=>f (fQ y)) (n0 2 v)
lemma f7{n:Z}(x:O)(f:(o n->O)->O)(u:Zc f):Zc (aE x f):=by
 let z:Zc (λy:hG O (o n)=>f (fQ y)):=u.comp_isClosedEmbedding (pj (o n) O).toHomeomorph.isClosedEmbedding
 exact(Gw x _ z).comp_isClosedEmbedding (pj (o n) O).symm.toHomeomorph.isClosedEmbedding
lemma gN{n:Z}(x:O)(f:(o n->O)->O) (w:Zc f)(u:G O ∞ f):G O ∞ (aE x f):=by
 let z:Zc (λy:hG O (o n)=>f (fQ y)):=w.comp_isClosedEmbedding (pj (o n) O).toHomeomorph.isClosedEmbedding
 let v:G O ∞ (λy:hG O (o n)=>f (fQ y)):=u.comp (pj (o n) O).contDiff
 exact(Jk x _ z v).comp (pj (o n) O).symm.contDiff
lemma wJ{n:Z}{x:O}{f:(o n->O)->O} (u:uI f⊆aP n x)(y:o n->O)(v:y∈uI f)(i:o n):y i<=x:=by
 let z:=u v;exact(KH (λj _=>(z.1 j).le) (dC i)).trans z.2.le
lemma fF{n:Z}(x:O)(f:(o n->O)->O) (z:uI f⊆aP n x)(v:o n->O)(w:∀i,0<=v i):aE x f v=∫y in Ici v,f y:=by
 unfold aE;rw[Ln x _ _ _ w]
 ·unfold Fd
  let u:=(Ac.volume_preserving_ofLp (o n)).setIntegral_preimage_emb (nO 2 (o n->O)).symm.measurableEmbedding f (Ici v)
  exact u
 ·intro y j i
  exact wJ z (fQ y) (YO f j) i
end
section
lemma jA{n:Z}(x:O)(f:(o n->O)->O)(z:uI f⊆aP n x):eo (aE x f) x:=by
 intro v e u
 rw[fF x f z v e];apply setIntegral_eq_zero_of_forall_eq_zero;intro y r;by_contra w;let t:=z (YO f w);let j:x<=qB y:=u.le.trans (df (λi _=>r i))
 exact(not_lt_of_ge j) t.2
lemma m7{n:Z}(x:O)(f:(o n->O)->O) (c:Zc f)(t:G O ∞ f) (u:uI f⊆aP n x) (v:hG O (o n))(b:∀i,0<=v i):dL (e9 (o n)) (λy:hG O (o n)=>(aE x f (fQ y):W)) v =(f (fQ v):W):=by
 let w:Zc (λy:hG O (o n)=>(f (fQ y):W)):=(c.comp_isClosedEmbedding (pj (o n) O).toHomeomorph.isClosedEmbedding).comp_left
   X8
 let e:G O ∞ (λy:hG O (o n)=>(f (fQ y):W)):=bN.contDiff.comp (t.comp (pj (o n) O).contDiff)
 let r:∀y∈uI (λy:hG O (o n)=>(f (fQ y):W)),∀i,y i<=x:=by
  intro y q i
  let j:=Vo (g:=(nl:O->W)) X8 (λy:hG O (o n)=>f (fQ y))
  let d:=Vp f (pj (o n) O).continuous;exact wJ u (fQ y) (d (j q)) i
 let z:=tZ n x _ w e r v b;rw[zY] at z;convert z using 1;congr 2
def kR(n m:Z):((o n->O)×(o m->O))≃ᵐ (o (n+m)->O):=(wh n m).toMeasurableEquiv
@[simp] lemma sw (n m:Z) (p:(o n->O)×(o m->O)):kR n m p=w0 p.1 p.2:=rfl
lemma mK(n m:Z):MeasurePreserving (kR n m):=by
 let e:=(XK.sumPiEquivProdPi (λ_:o n ⊕ o m=>O)).symm.trans (nN (λ_:o (n+m)=>O) Ad)
 let x:kR n m=e:=by
  ext p i;change w0 p.1 p.2 i=e p i;cases i using w1 with
  | left i=>simp[e,nK,nH,uk]
  | right i=>simp[e,nK,nH,uk]
 rw[x]
 exact(volume_measurePreserving_piCongrLeft (λ_:o (n+m)=>O) Ad).comp (volume_measurePreserving_sumPiEquivProdPi_symm (λ_:o n ⊕ o m=>O))
def aY{n m:Z}(f:(o n->O)->O) (g:(o m->O)->O)(v:o (n+m)->O):O:=f (λi=>v (i.castAdd m))*g (λi=>v (i.natAdd n))
@[simp] lemma jN {n m:Z} (f:(o n->O)->O) (g:(o m->O)->O) (v:o n->O) (w:o m->O):aY f g (w0 v w)=f v*g w:=by
 simp[aY]
lemma bF{n m:Z}(f:(o n->O)->O) (g:(o m->O)->O)(z:Zc f)(u:Zc g):Zc (aY f g):=by
 let x:Us ((uI f)×ˢ (uI g)):=z.isCompact.prod u.isCompact
 let v:Zc (λp:(o n->O)×(o m->O)=>f p.1*g p.2):=by apply x.of_isClosed_subset Ht;apply jj _ x.isClosed;intro p w;let y:=Eh.mp w;exact⟨YO f y.1,YO g y.2⟩
 exact v.comp_isClosedEmbedding (wh n m).symm.isClosedEmbedding
lemma bZ{n m:Z}(f:(o n->O)->O) (g:(o m->O)->O)(x:G O ∞ f)(y:G O ∞ g):G O ∞ (aY f g):=by
 unfold aY
 exact(x.comp (UE.mpr (λi=>Jp O O (i.castAdd m)))).mul (y.comp (UE.mpr (λi=>Jp O O (i.natAdd n))))
lemma d9{n m:Z}{a b:O} (f:(o n->O)->O)(g:(o m->O)->O) (u:uI f⊆aP n a)(w:uI g⊆aP m b):uI (aY f g)⊆aP (n+m) (a+b):=by
 intro v j
 let y:(λi:o n=>v (i.castAdd m))∈uI f:=by
  exact Vp (f:=λx:o (n+m)->O=>λi:o n=>x (i.castAdd m)) f (Jr (λi=>BO _)) (tsupport_mul_subset_left j)
 let z:(λi:o m=>v (i.natAdd n))∈uI g:=by
  exact Vp (f:=λx:o (n+m)->O=>λi:o m=>x (i.natAdd n)) g (Jr (λi=>BO _)) (tsupport_mul_subset_right j)
 refine⟨?_,?_⟩
 ·intro i
  cases i using w1 with
  | left i=>exact(u y).1 i
  | right i=>exact(w z).1 i
 ·change(∑i,v i)<a+b
  rw[wV];exact add_lt_add (u y).2 (w z).2
lemma Rg{n m:Z}(f:(o n->O)->O) (g:(o m->O)->O)(v:o n->O)(w:o m->O):(∫y in Ici (w0 v w),aY f g y) =(∫y in Ici v,f y)*(∫y in Ici w,g y):=by
 have j:(kR n m) ⁻¹' Ici (w0 v w)=(Ici v)×ˢ (Ici w):=by
  ext p;change(∀i,w0 v w i<=w0 p.1 p.2 i)↔_;constructor
  ·intro h
   exact⟨λi=>by simpa using h (i.castAdd m),λi=>by simpa using h (i.natAdd n)⟩
  ·rintro⟨z,u⟩ i
   cases i using w1 with
   | left i=>simpa using z i
   | right i=>simpa using u i
 have x:=(mK n m).setIntegral_preimage_emb (kR n m).measurableEmbedding (aY f g) (Ici (w0 v w))
 rw[j] at x;rw[<-x];simp only[sw,jN];rw[Measure.volume_eq_prod,<-Measure.prod_restrict];exact integral_prod_mul f g
lemma pJ{n m:Z}{a b:O} (f:(o n->O)->O)(g:(o m->O)->O) (x:uI f⊆aP n a)(y:uI g⊆aP m b) (v:o n->O)(w:o m->O)(z:∀i,0<=v i)(u:∀i,0<=w i):aE (a+b) (aY f g) (w0 v w) =aE a f v*aE b g w:=by
 rw[fF (a+b) _ (d9 f g x y),fF a f x _ z,fF b g y _ u,Rg]
 intro i;cases i using w1 with
 | left i=>simpa using z i
 | right i=>simpa using u i
@[simp] lemma Ov (X:Z) {n m:Z} (d:o n->Z) (e:o m->Z):e6 X (w0 d e)=w0 (e6 X d) (e6 X e):=by
 ext i;cases i using w1 <;> simp[e6]
@[simp] lemma Kp (X:Z) {n m:Z} (F:(o n->O)->O) (Vxg:(o m->O)->O) (d:o n->Z) (e:o m->Z):aV X (aY F Vxg) (w0 d e)=aV X F d*aV X Vxg e:=by
 simp[aV,Ov,jN,wa,wG,wE]
 ring
lemma zj(X M:Z){n m:Z} (F:(o n->O)->O)(x:(o m->O)->O)(b:o n->Z)(c:o m->Z):aO X (aY F x) M (w0 b c)=aO X F M b*aO X x M c:=by
 unfold aO;rw[Vw,<-Vx];symm;apply zl (wg n m)
 ·intro p
  simp[d8,Qf,o.appendEquiv_apply];constructor
  ·rintro⟨y,z⟩ i
   cases i using w1 with
   | left i=>simpa using y i
   | right i=>simpa using z i
  ·intro h
   exact⟨λi=>by simpa using h (i.castAdd m),λi=>by simpa using h (i.natAdd n)⟩
 ·intro p _
  exact(Kp X F x p.1 p.2).symm
lemma mD{y:Type*}[Y y][QF y]{X:Z}(u:2<=X)(M:Z)(b:y->Z)(F x:(y->O)->O)(z:∀v,(∀i,0<=v i)->F v=x v):aO X F M b=aO X x M b:=by
 apply dU rfl;intro d w;unfold aV;congr 1;apply z;apply kP u;intro i;exact FP ((Qf.mp w) i)
lemma k8{n m:Z}{a b:O} (f:(o n->O)->O)(g:(o m->O)->O) (u:uI f⊆aP n a)(w:uI g⊆aP m b){X:Z}(y:2<=X)(M:Z)(s:o n->Z)(t:o m->Z):aO X (aE (a+b) (aY f g)) M (w0 s t)=
  aO X (aE a f) M s*aO X (aE b g) M t:=by
 rw[<-zj];apply mD y;intro v x
 let v1:o n->O:=λi=>v (i.castAdd m);let v2:o m->O:=λi=>v (i.natAdd n);let z:v=w0 v1 v2:=by ext i;cases i using w1 <;> simp[v1,v2]
 rw[z,jN];exact pJ f g u w v1 v2 (λi=>x _) (λi=>x _)
@[simp] lemma QG (X:Z) {n:Z} (d:o n->Z) (e:Z):e6 X (w3 d e)=w3 (e6 X d) (P e/P X):=by
 ext i;cases i using wH <;> simp[e6]
lemma GZ(X:Z){n:Z} (F:(o (n+1)->O)->O)(d:o n->Z):aV X F (w3 d 1)=aV X (λv=>F (w3 v 0)) d:=by
 simp[aV,QG,wU]
lemma zA{X M a n:Z}(x:2<=X)(y:X<M+a) (F:(o (n+1)->O)->O){Z9:O}(i7:Z9<1)(z:eo F Z9)(d:o n->Z)(u:∀i,0<d i):aV X F (w3 d (M+a))=0:=by
 let v:0<M+a:=by omega
 let U3:=kP x (d:=w3 d (M+a)) (by intro i;cases i using wH <;> simp[v,u])
 let w:Z9<∑i,e6 X (w3 d (M+a)) i:=by
  apply i7.trans;apply km _ (KH (λi _=>U3 i) (dC (wF n)));simp[e6,wR];apply(HE (b9 x)).mpr
  simpa[qn] using O.log_lt_log (mod_cast(by omega:0<X)) (mod_cast y)
 rw[aV,z _ U3 w,qD]
lemma SK(X M:Z){n:Z}(F:(o (n+1)->O)->O) (b:o n->Z)(a:Z):aO X F M (w3 b a)= ∑r∈(M+a).divisors,∑d∈Aa (λi=>(M+b i).divisors),aV X F (w3 d r):=by
 unfold aO;rw[<-Vx];symm;apply zl (wm (λ_:o (n+1)=>Z))
 ·intro p
  simp[d8,Qf,wm];constructor
  ·rintro⟨x,y⟩ i
   cases i using wH with
   | last=>simpa using x
   | cast i=>simpa using y i
  ·intro h
   exact⟨by simpa using h (wF n),λi=>by simpa using h i.castSucc⟩
 ·intro p _
  rfl
lemma xQ{X M a n:Z}(z:2<=X)(y:X<M+a) (x:ZA (M+a))(F:(o (n+1)->O)->O){Z9:O}(i7:Z9<1)(u:eo F Z9)(b:o n->Z):aO X F M (w3 b a)=aO X (λv=>F (w3 v 0)) M b:=by
 rw[SK,x.divisors];rw[FZ (by simpa using x.ne_one.symm),N0]
 let j:(∑d∈Aa (λi=>(M+b i).divisors),aV X F (w3 d (M+a)))=0:=by
  apply da;intro d w
  exact zA z y F i7 u d (λi=>FP ((Qf.mp w) i))
 rw[j,ji];apply dU rfl;intro d _;exact GZ X F d
@[simp] lemma Ow {ι α:Type*} [Y ι]
 (b:ι->α) (r:α) (i:ι):ow b r i=if b i=r then 1 else 0:=by
 simp[ow,pz,dR]
lemma NU{x z:Type*}[Y x](b:x->z)(R:N z)(y:j3 b R->O)(u:∀r,0<=y r)(i:x):0<=jt (λr:j3 b R=>ow b r.val) y i:=by
 simp only[jt,pz,dR,fA,u2,Ow];exact dj (λr _=>kz (u r) (by split_ifs <;> norm_num))
lemma Ly{x u:Type*}[Y x](b:x->u)(R:N u)(i:x) (w:(dn.filter λj=>b j=b i).card=1) (y:j3 b R->O):jt (λr:j3 b R=>ow b r.val) y i=0:=by
 simp[jt,pz,dR,fA,u2,Ow]
 apply da;intro r _;let t:b i≠r.val:=by intro v;let z:=(d0.mp r.property).2;rw[<-v,w] at z;norm_num at z
 simp[t]
lemma vO{n:Z}{x:O} (f:(o n->O)->O)(d:Zc f)(t:G O ∞ f) (w:uI f⊆aP n x){z:Type*}(b:o n->z)(R:N z)(c:∀i,b i∈R) (u:∀r∈R,(dn.filter λi=>b i=r).card<=2) (e:Zc (λv:hG O (o n)=>(aE x f (fQ v):W)))
 (j:G O ∞ (λv:hG O (o n)=>(aE x f (fQ v):W))):dD (bU (aR (o n)) (λv=>(aE x f (fQ v):W)) e j) (cP b R)=∫y,(f (jt (λr:j3 b R=>ow b r.val) y).ofLp:W)
   ∂c9 (j3 b R):=by
 rw[Jj b R c u];apply du;rw[jh]
 filter_upwards[dt (J8x.pi U9 (λ_ _=>kr))] with y g
 exact m7 x f d t w _ (NU b R y (λr=>(g r (BC r)).le))
lemma tD{n:Z}{x:O} (f:(o n->O)->O)(l:Zc f)(c:G O ∞ f) (u:uI f⊆aP n x){w:Type*}(b:o n->w)(R:N w)(q:∀i,b i∈R) (t:∀r∈R,(dn.filter λi=>b i=r).card<=2) (i:o n)(Q:(dn.filter λj=>b j=b i).card=1)
 (g:Zc (λv:hG O (o n)=>(aE x f (fQ v):W)))(e:G O ∞ (λv:hG O (o n)=>(aE x f (fQ v):W))):dD (bU (aR (o n))
  (λv=>(aE x f (fQ v):W)) g e) (cP b R)=0:=by
 rw[vO f l c u b R q t];apply integral_eq_zero_of_ae
 filter_upwards[] with y
 let S:f (jt (λr:j3 b R=>ow b r.val) y).ofLp=0:=by by_contra d;let z:=(u (YO f d)).1 i;let a:=Ly b R i Q y;change 0<jt (λr:j3 b R=>ow b r.val) y i at z;rw[a] at z;exact lt_irrefl _ z
 simp[S]
@[simp] lemma U4 {n:Z} {α:Type*} (y z:o n->α) (i:o n):w0 y z (i.addNat n)=z i:=by
 rw[<-o.natAdd_eq_addNat,wE]
def Dw(n:Z):o (n+n)->o n:=w0 id id
lemma Kq{n:Z}(r:o n){K:Type*}[h7 K](w:o (n+n)->K):(∑i∈dn.filter (λi=>Dw n i=r),w i)=w (r.castAdd n)+w (r.natAdd n):=by
 rw[dc,wV];simp[Dw]
@[simp] lemma Tj {n:Z} (r:o n):(dn.filter λi=>Dw n i=r).card=2:=by
 simpa using Kq r (λ_=>(1:Z))
lemma z4{n:Z}(i j:o n):i.castAdd n≠j.addNat n:=by intro h;let x:=jk wn h;simp[wZ,o.val_addNat] at x;omega
lemma NV{n:Z}(i j:o n):i.addNat n≠j.castAdd n:=(z4 j i).symm
def tP{x:Type*}(r:Zb x)(y:Type*):={b:x->y // uu b=r}
def Fw{z y:Type*}{r:Zb z}(b:tP r y):Zq r->y:=Zq.lift b.val (by intro i j x;rw[<-b.property] at x;exact x)
@[simp] lemma VT {ι α:Type*} {r:Zb ι} (b:tP r α) (i:ι):Fw b (f2 r i)=b.val i:=rfl
lemma Ox{u z:Type*}{r:Zb u}(b:tP r z):dq (Fw b):=by
 intro x y
 induction x using f1 with | h i=>induction y using f1 with | h j=>
   intro h;apply Zq.sound;rw[<-b.property];exact h
def eW{x y:Type*}[Y x][Y y](r:Zb x):N (x->y):=dn.filter (λb=>uu b=r)
@[simp] lemma nL {ι α:Type*} [Y ι] [Y α]
 (r:Zb ι) (b:ι->α):b∈eW r↔uu b=r:=by
 simp[eW]
noncomputable instance UC (ι:Type*) [Y ι]:Y (Zb ι):=ņ (λr:Zb ι=>r.r) (λ_ _ h=>uv (by intro i j;exact Iff.of_eq (jl (jl h i) j)))
lemma Dx{x α K:Type*}[Y x][Y α][h7 K](f:(x->α)->K):(∑r:Zb x,∑b∈eW (y:=α) r,f b)=∑b:x->α,f b:=by
 simp[eW];exact VH (λ_ _=>dC _) _
lemma wL{z w t:Type*}[Y z](a:z->w)(b:z->t)(u:∀i j,a i=a j↔b i=b j):cP a (dn.image a)=cP b (dn.image b):=by
 ext S;simp only[dK];constructor <;> rintro⟨v,h⟩
 ·exact⟨v,λi x j y=>(u i j).mp (h i x j y)⟩
 ·exact⟨v,λi x j y=>(u i j).mpr (h i x j y)⟩
lemma RH{m n:Z}{x:Type*}(a:o m->x)(b:o n->x)(r:x):(dn.filter λi=>w0 a b i=r).card=(dn.filter λi=>a i=r).card+(dn.filter λi=>b i=r).card:=by
 simp only[N.card_eq_sum_ones,dc,wV,wG,wE]
lemma Lz{m n:Z}{z:Type*} (a:o m->z)(b:o n->z)(u:dq a)(v:dq b)(r:z):(dn.filter λi=>w0 a b i=r).card<=2:=by
 rw[RH];let w:(dn.filter λi=>a i=r).card<=1:=by apply Nb.mpr;intro i x j y;exact u ((d0.mp x).2.trans (d0.mp y).2.symm)
 let t:(dn.filter λi=>b i=r).card<=1:=by apply Nb.mpr;intro i x j y;exact v ((d0.mp x).2.trans (d0.mp y).2.symm)
 omega
lemma Oy{m n:Z}{x:Type*} (a:o m->x)(b:o n->x)(z:dq a) (i:o m)(v:a i∉ZB b):(dn.filter λj=>w0 a b j=w0 a b (i.castAdd n)).card=1:=by
 let u:(dn.filter λj=>w0 a b j=w0 a b (i.castAdd n))= {i.castAdd n}:=by
  ext j;cases j using w1 with
  | left j=>simp[z.eq_iff]
  | right j=>
   let w:b j≠a i:=λh=>v ⟨j,h⟩;let y:w4 m j≠i.castAdd n:=by intro h;let t:=jk wn h;simp[wi,wZ] at t;omega
   simp[w,y]
 rw[u,VX]
lemma NW{m n:Z}{x:Type*} (a:o m->x)(b:o n->x)(z:dq b) (i:o n)(v:b i∉ZB a):(dn.filter λj=>w0 a b j=w0 a b (i.natAdd m)).card=1:=by
 let u:(dn.filter λj=>w0 a b j=w0 a b (i.natAdd m))= {i.natAdd m}:=by
  ext j;cases j using w1 with
  | left j=>
   let w:a j≠b i:=λh=>v ⟨j,h⟩;let y:j.castAdd n≠w4 m i:=by intro h;let t:=jk wn h;simp[wi,wZ] at t;omega
   simp[w,y]
  | right j=>simp[z.eq_iff]
 rw[u,VX]
lemma mL{m n:Z}{x:O} (f:(o m->O)->O)(g:(o n->O)->O) (A:Zc f)(H:Zc g) (S:G O ∞ f)(R:G O ∞ g) (Q:uI f⊆aP m x)(l:uI g⊆aP n x){d:Type*}(a:o m->d)(b:o n->d) (t:dq a)(e:dq b)(q:ZB a≠ZB b)
 (w:Zc (λv:hG O (o (m+n))=>(aE (x+x) (aY f g) (fQ v):W)))(u:G O ∞ (λv:hG O (o (m+n))=>(aE (x+x) (aY f g) (fQ v):W))):dD (bU (aR (o (m+n))) (λv=>(aE (x+x) (aY f g) (fQ v):W)) w u)
  (cP (w0 a b) (dn.image (w0 a b)))=0:=by
 let F:∃i:o (m+n),(dn.filter λj=>w0 a b j=w0 a b i).card=1:=by
  by_cases z:ZB a⊆ZB b
  ·let c:¬ZB b⊆ZB a:=λh=>q (hW.Subset.antisymm z h)
   obtain⟨v,⟨i,rfl⟩,y⟩:=ĥ.mp c;exact⟨i.natAdd m,NW a b e i y⟩
  ·obtain⟨v,⟨i,rfl⟩,y⟩:=ĥ.mp z
   exact⟨i.castAdd n,Oy a b t i y⟩
 obtain⟨i,y⟩:=F
 exact tD (aY f g) (bF f g A H) (bZ f g S R) (d9 f g Q l) (w0 a b) _ (λi=>FO _ (dC _)) (λr _=>Lz a b t e r) i y w u
def RY{y x:Type*}{r:Zb y}(b:tP r x):Zq r ↪ x:=⟨Fw b,Ox b⟩
def RZ{y x:Type*}(r:Zb y)(e:Zq r ↪ x):tP r x:=⟨λi=>e (f2 r i),by
 apply uv;intro i j;change e (f2 r i)=e (f2 r j)↔r i j;rw[e.injective.eq_iff,Zq.eq]⟩
def Oz{z y:Type*}(r:Zb z):tP r y≃(Zq r ↪ y) where
 toFun:=RY
 invFun:=RZ r
 left_inv b:=by apply po;rfl
 right_inv e:=by
  apply Function.Embedding.ext;intro x
  induction x using f1 with | h i=>rfl
def RI{x α:Type*}[Y x][Y α](r:Zb x):{b // b∈eW (y:=α) r}≃(Zq r ↪ α):=(uf (λb=>nL r b)).trans (Oz r)
lemma oP{lam:O}(c8:0<=lam):bf (λX:Z=>(aD lam X:O)/P X) bg (𝓝 lam):=by
 let u:bf (λX:Z=>P (X:O)) bg bg:=h5.comp uF
 let x:=Tg.comp u;let z:bf (λX:Z=>lam-(P (X:O))⁻¹) bg (𝓝 lam):=by simpa using uE.sub x
 apply Th z uE
 ·filter_upwards[bh 2] with X y
  let v:=b9 y;apply(kh v).mpr;let j:=(eQ (lam*P (X:O))).le;dsimp[aD];let w:(lam-(P (X:O))⁻¹)*P X=lam*P X-1:=by field_simp
  rw[w];linarith
 ·filter_upwards[bh 2] with X y
  exact(jx (b9 y)).mpr (kF c8 y)
lemma lH{lam:O}(c8:0<lam):bf (aD lam) bg bg:=by
 exact uG.comp ((h5.comp uF).const_mul_atTop c8)
lemma n5{lam:O}(c8:0<=lam)(K:Z):∀ᶠ X:Z in bg,K*aD lam X<=gX 2 (P X):=by
 let y:bf (λX:Z=>P (X:O)) bg bg:=h5.comp uF
 filter_upwards[bh 2,y.eventually_ge_atTop ((K:O)*lam)] with X x z
 apply(eN (by positivity:0<=(P (X:O))^2)).mpr;push_cast;let u:=kF c8 x;nlinarith[kw u (eC K),kx z (b9 x).le]
lemma p9(s:Z){K:Z}(w:0<K) (H:Z->Z)(a:Z->o s->D)(v:bf H bg bg) (u:∀ᶠ X:Z in bg,nI (h:=H X) (a X) (K*H X)):bf (λX=>i9 (h:=H X) (a X)) bg (𝓝 1):=by
 apply Metric.tendsto_nhds.mpr;intro e x;obtain⟨y,z⟩:=Mb s w x
 filter_upwards[v.eventually_ge_atTop y,u] with X j t
 exact(by simpa[nm] using z (H X) j (a X) t)
def bT{x:Type*}[Y x](r:Zb x):x->Z:=λi=>(B1 (Zq r) (f2 r i)).val
lemma n6{x:Type*}[Y x](r:Zb x):uu (bT r)=r:=by
 apply uv;intro i j
 change(B1 (Zq r) (f2 r i)).val=(B1 (Zq r) (f2 r j)).val↔r i j
 rw[wl,(B1 (Zq r)).injective.eq_iff,Zq.eq]
lemma qd{s h:Z}(a:D)(n:o s->o h):dq (cw (λ_=>a) n)↔dq n:=by
 constructor
 ·intro y i j x
  apply y;simp[cw,x]
 ·intro y i j x
  apply y;let z:(n i:Z)=(n j:Z):=mod_cast(add_left_cancel x:(n i:D)=(n j:D))
  exact wf z
def jF{x:Type*}[Y x](r:Zb x)(h:Z)(a:D):{b // b∈eW (y:=o h) r}≃
 {n // n∈aW (s:=dp (Zq r)) (h:=h) (λ_=>a)}:=(RI r).trans ((hC.embeddingCongr (B1 (Zq r)) (uj (o h))).trans ((hC.subtypeInjectiveEquivEmbedding _ _).symm.trans
    (uf (λn=>by simp[aW,d0,dC,Q5,qd]))))
@[simp] lemma Mz {ι:Type*} [Y ι] (r:Zb ι) (h:Z) (a:D) (b:{b // b∈eW (y:=o h) r}) (j:o (dp (Zq r))):(jF r h a b).val j=Fw ⟨b.val,(nL r b.val).mp b.property⟩ ((B1 (Zq r)).symm j):=rfl
lemma G7{u x z:Type*}(b:u->x)(f:x->z)(y:dq f):uu (f∘b)=uu b:=by
 apply uv;intro i j;exact y.eq_iff
lemma NY{x:Type*}[Y x](r:Zb x):uu (λi=>(bT r i:D))=r:=by
 let h:=G7 (bT r) (λn:Z=>(n:D)) (by intro m n y;exact_mod_cast(show(m:D)=(n:D) from y));exact h.trans (n6 r)
lemma OC{z:Type*}[Y z](b c:z->D)(h:uu b=uu c):dM b=dM c:=by
 ext S;simp only[dM,dK];have v (i j:z):b i=b j↔c i=c j:=by change(uu b) i j↔(uu c) i j;rw[h]
 constructor <;> rintro⟨u,w⟩
 ·exact⟨u,λi x j y=>(v i j).mp (w i x j y)⟩
 ·exact⟨u,λi x j y=>(v i j).mpr (w i x j y)⟩
def j4{x:Type*}[Y x](r:Zb x):N (N x):=dM (λi=>(bT r i:D))
lemma Et(X M:Z)(F:(o 0->O)->O)(b:o 0->Z):aO X F M b=F 0:=by
 let h:Aa (λi=>(M+b i).divisors)={(0:o 0->Z)}:=by ext d;simp[funext_iff]
 rw[aO,h,N0];simp[aV,o.prod_univ_zero,qn];congr 1;ext i;exact o.elim0 i
lemma D7{X M b:Z}(z:2<=X)(y:X<M+b) (u:ZA (M+b))(x:(o 1->O)->O){Z9:O} (i7:Z9<1)(cD:eo x Z9):aO X x M (λ_=>b)=x 0:=by
 let v:(λ_:o 1=>b)=w3 (0:o 0->Z) b:=by ext i;fin_cases i;rfl
 rw[v,xQ z y u x i7 cD,Et];congr 1
lemma z5{X M b x:Z}(z:2<=X)(u:M+b<=x)(RO:1<=x):Zg (M+b)/P X<=P x/P X:=by
 apply js _ (b9 z).le;by_cases y:ZA (M+b)
 ·rw[Zg,kY y]
  exact eh (mod_cast y.pos) (mod_cast u)
 ·rw[Zg,kX y]
  exact ej (mod_cast RO)
lemma Jm{X M b y:Z}(z:2<=X)(w:X<M+b) (j:M+b<=y)(RO:1<=y)(x:(o 1->O)->O){Z9:O} (i7:Z9<1)(cD:eo x Z9)(v:x 0=1):Zg (M+b)/P X<=(P y/P X)*aO X x M (λ_=>b)^2:=by
 by_cases u:ZA (M+b)
 ·rw[D7 z w u x i7 cD,v,qp,q0]
  exact z5 z j RO
 ·rw[Zg,kX u,KB]
  exact kz (k2 (ej (mod_cast RO)) (b9 z).le) (u3 _)
lemma G8{x:Type*}[QF x](B:N x)(f:x->O):(∑b∈B,f b)^2=(∑b∈B,f b^2)+∑b∈B,∑c∈B.erase b,f b*f c:=by
 rw[u0,Vw,<-dP];apply dU rfl;intro b y;rw[<-db B (λc=>f b*f c) y];ring
lemma LD{X M y:Z}(v:2<=X)(RO:1<=y) (B:N Z)(d:∀b∈B,X<M+b)(w:∀b∈B,M+b<=y) (x:(o 1->O)->O){Z9:O} (i7:Z9<1)(cD:eo x Z9)(r:x 0=1):Fg X B M^2<=(P y/P X)*Fg X B M+
  (P y/P X)^2*∑b∈B,∑c∈B.erase b,aO X x M (λ_=>b)^2*aO X x M (λ_=>c)^2:=by
 let t:=λb=>Zg (M+b)/P X;let q:=P y/P X;let u:=λb=>aO X x M (λ_=>b)
 have j (b:Z):0<=t b:=k2 (Ey _) (b9 v).le;let i:0<=q:=k2 (ej (mod_cast RO)) (b9 v).le;let a:Fg X B M=∑b∈B,t b:=by rw[Fg,dZ]
 have Oa (b:Z) (z:b∈B):t b<=q:=z5 v (w b z) RO;have SI (b:Z) (z:b∈B):t b<=q*(u b)^2:=Jm v (d b z) (w b z) RO x i7 cD r
 rw[a,G8,dE,dE];apply jJ
 ·apply df
  intro b z;simpa[u0] using kx (Oa b z) (j b)
 ·apply df
  intro b z;rw[dE];apply df;intro c g;let e:=N.mem_of_mem_erase g
  let l:=kv (SI b z) (SI c e) (j c) (kz i (u3 (u b)))
  dsimp[q,u] at l;nlinarith
def cW{n s h:Z}(p:o n->o s) (a:o s->Z)(u:o s->o h):o n->Z:=λi=>a (p i)+(u (p i):Z)
lemma xT{n s h:Z}(p:o n->o s) (a:o s->Z)(u:o s->o h) (z:u∈aW (λj=>(a j:D))):dM (λi=>(cW p a u i:D))=dM (λi=>((p i).val:D)):=by
 apply OC;apply uv;intro i j;let y:=(d0.mp z).2;change((cW p a u i:D)=(cW p a u j:D))↔((p i).val:D)=((p j).val:D)
 have x (i:o n):(cW p a u i:D)=cw (λj=>(a j:D)) u (p i):=by simp[cW,cw,Ax]
 rw[x,x,y.eq_iff];constructor
 ·intro h;rw[h]
 ·intro h;apply wf;exact_mod_cast h
lemma z6{n s h:Z}(p:o n->o s) (y:AW p)(a:o s->Z)(u:o s->o h):(dn.image λi=>(cW p a u i:D))=dn.image (cw (λj=>(a j:D)) u):=by
 ext x;simp[d1,dC,Q5];constructor
 ·rintro⟨i,rfl⟩
  exact⟨p i,by simp[cw,cW,Ax]⟩
 ·rintro⟨j,rfl⟩
  obtain⟨i,rfl⟩:=y j;exact⟨i,by simp[cw,cW,Ax]⟩
lemma qg{n s:Z}(p:o n->o s) (u:AW p):(∑S∈dM (λi=>((p i).val:D)),(-1:D)^S.card)=-(s:D):=by
 rw[Pw]
 let z:(dn.image λi=>((p i).val:D))=dn.image (λj:o s=>(j.val:D)):=by
  ext x;simp[d1,dC,Q5];constructor
  ·rintro⟨i,rfl⟩;exact⟨p i,rfl⟩
  ·rintro⟨j,rfl⟩;obtain⟨i,rfl⟩:=u j;exact⟨i,rfl⟩
 rw[z,ED]
 ·simp[bo,Ar]
 ·intro i j y;apply wf;exact_mod_cast(show(i.val:D)=(j.val:D) from y)
lemma N4{s h:Z}(a:o s->D) (f g:(o s->o h)->W){L E:O}(x:0<L)(w:0<=E) (v:∀u∈aW a,‖(L:W)^s*f u-g u‖<=E):‖(∑u∈aW a,f u)-(∑u∈aW a,g u)/(L:W)^s‖<=((h:O)/L)^s*E:=by
 let y:‖∑u∈aW a,((L:W)^s*f u-g u)‖<=(h:O)^s*E:=by
  calc
   _<=∑_u∈aW (h:=h) a,E:=norm_sum_le_of_le _ v
   _=((aW (h:=h) a).card:O)*E:=by simp
   _<=(h:O)^s*E:=by
    apply kx _ w;let j:=bn (show aW (h:=h) a⊆dn from FW _)
    simpa[bo,VG,Ar,eG] using (show((aW (h:=h) a).card:O)<=(dp (o s->o h):O) from mod_cast j)
 rw[dk,<-dE] at y;let z:(L:W)≠0:=mod_cast ne_of_gt x
 let t:(∑u∈aW a,f u)-(∑u∈aW a,g u)/(L:W)^s=((L:W)^s*(∑u∈aW a,f u)-∑u∈aW a,g u)/(L:W)^s:=by
  field_simp[z]
 rw[t,qS,qe,bM,en,jH x];apply(jx (qx x _)).mpr;apply kl y;apply le_of_eq;rw[kE];field_simp
lemma sI(s:Z)(H:Z->Z)(a:Z->o s->D) (L E:Z->O)(lam:O) (f g:(X:Z)->(o s->o (H X))->W) (w:∀ᶠ X in bg,0<L X) (y:bf (λX=>(H X:O)/L X) bg (𝓝 lam)) (v:bf E bg (𝓝 0))
 (z:∀ᶠ X in bg,∀u∈aW (a X),‖(L X:W)^s*f X u-g X u‖<=E X):bf (λX=>(∑u∈aW (a X),f X u)-(∑u∈aW (a X),g X u)/(L X:W)^s) bg (𝓝 0):=by
 apply squeeze_zero_norm' (a:=λX=>((H X:O)/L X)^s*|E X|)
 ·filter_upwards[w,z] with X Qg j
  exact N4 (a X) (f X) (g X) Qg (j0 _) (λu t=>(j u t).trans (kg _))
 ·simpa[Fa,qD] using(y.pow s).mul v.abs
lemma wM{s h K:Z}(a:o s->Z)(x:∀j,a j<=K*h):nI (h:=h) (λj=>(a j:D)) ((K+1)*h):=by
 intro u i j;dsimp[cw];let v:=(u i).isLt;let w:=(u j).isLt;let y:=x i;let z:=x j;let t:K*h+h=(K+1)*h:=by ring
 omega
lemma tJ{n s K:Z}{lam:O}(c8:0<lam) (p:o (n+1)->o s)(b:AW p) (a:Z->o s->Z) (r:∀ᶠ X:Z in bg,∀j,a X j<=K*aD lam X) (F:(o (n+1)->O)->O)(Z9:O) (i7:0<=Z9)(qG:Z9<1)(cD:eo F Z9)
 (z:Zc (λv:hG O (o (n+1))=>(F (fQ v):W)))(y:G O ∞ (λv:hG O (o (n+1))=>(F (fQ v):W)))(M:O)(T:0<=M)(R:∀v,(∀i,0<=v i)->|F v|<=M):bf (λX:Z=>∑u∈aW (h:=aD lam X) (λj=>(a X j:D)),
  (Zk X (λm=>aO X F m (cW p (a X) u)):W)) bg
  (𝓝 ((lam:W)^s*dD (bU (aR (o (n+1)))
    (λv=>(F (fQ v):W)) z y) (dM (λi=>((p i).val:D))))):=by
 let B:=dM (λi=>((p i).val:D))
 let c:=dD (bU (aR (o (n+1))) (λv=>(F (fQ v):W)) z y) B
 let H:=aD lam;let az:=λX j=>(a X j:D);let f:=λX (u:o s->o (H X))=>(Zk X (λm=>aO X F m (cW p (a X) u)):W)
 let g:=λX (u:o s->o (H X))=>(g9 (dn.image (cw (az X) u)):W)*c
 obtain⟨E,A,S⟩:=wY F Z9 i7 qG cD
  z y M T R B (Dr _) s 2 (by omega)
  (qg p b)
 have TU:∀ᶠ X in bg,∀u∈aW (az X),‖(P X:W)^s*f X u-g X u‖<=E X:=by
  filter_upwards[S,r,n5 c8.le (2*(K+1))]
   with X x Q TJ
  intro u hu;have U (i:o (n+1)):cW p (a X) u i<=(K+1)*H X:=by have hi:=(u (p i)).isLt;have d:=Q (p i);dsimp[H] at hi;dsimp[cW,H];rw[Ĵ,qn];omega
  have q:=x (cW p (a X) u) (xT p (a X) u hu) ((K+1)*H X) U (by simpa only[ĭ] using TJ)
  rw[z6 p b] at q;exact q
 have e:∀ᶠ X:Z in bg,0<P X:=by
  filter_upwards[bh 2] with X x
  exact b9 x
 have t:=oP c8.le;have he:=sI s H az (λX=>P X) E lam f g e t A TU
 have Uv:bf (λX=>i9 (h:=H X) (az X)) bg (𝓝 1):=by
  apply p9 s (K:=K+1) (by omega) H az (lH c8)
  filter_upwards[r] with X x
  exact wM (a X) x
 have l:bf (λX=>(∑u∈aW (az X),g X u)/(P X:W)^s)
  bg (𝓝 ((lam:W)^s*c)):=by
  have d:=((bB.continuousAt.tendsto.comp t).pow s).mul (bB.continuousAt.tendsto.comp Uv)
  have w:=d.mul_const c;simp only[bV,q0] at w;apply w.congr'
  filter_upwards[e,(lH c8).eventually_ge_atTop 1] with X Qg Uh
  have Ww:((H X:Z):W)≠0:=by exact_mod_cast(show H X≠0 by dsimp[H];omega)
  have Xc:(P X:W)≠0:=by exact_mod_cast ne_of_gt Qg
  change(((H X:O)/(P X):O):W)^s*(i9 (h:=H X) (az X):W)*c =(∑u∈aW (az X),g X u)/(P X:W)^s
  simp only[g,<-dh,<-bb,i9,bO,bW,bS];rw[kE];field_simp
 have h:=he.add l;simp only[u4,uJ] at h;exact h
lemma Rh{X:Z}(f g:Z->O)(h:∀m∈bk X (2*X),f m<=g m):Zk X f<=Zk X g:=by
 exact js (df h) (eC X)
lemma T9(X:Z)(f g:Z->O):Zk X (λm=>f m+g m)=Zk X f+Zk X g:=by
 rw[Zk,dP,Ji];rfl
lemma kJ(X:Z)(c:O)(f:Z->O):Zk X (λm=>c*f m)=c*Zk X f:=by
 simp[Zk,<-dE,ku]
lemma iW{x:Type*}(X:Z)(S:N x)(f:x->Z->O):Zk X (λm=>∑i∈S,f i m)=∑i∈S,Zk X (f i):=by
 unfold Zk;rw[dT,dZ]
lemma Kr{s K:Z}{lam:O}(c8:0<lam) (a:Z->o s->Z) (w:∀ᶠ X:Z in bg,∀j,a X j<=K*aD lam X)(c:W):bf (λX:Z=>(∑u∈aW (h:=aD lam X) (λj=>(a X j:D)),(g9 (dn.image (cw (λj=>(a X j:D)) u)):W)*c)/
   (P X:W)^s) bg (𝓝 ((lam:W)^s*c)):=by
 let H:=aD lam;let az:=λX j=>(a X j:D)
 have v:∀ᶠ X:Z in bg,0<P X:=by
  filter_upwards[bh 2] with X x
  exact b9 x
 have z:=oP c8.le
 have Uv:bf (λX=>i9 (h:=H X) (az X)) bg (𝓝 1):=by
  apply p9 s (K:=K+1) (by omega) H az (lH c8)
  filter_upwards[w] with X x
  exact wM (a X) x
 have t:=((bB.continuousAt.tendsto.comp z).pow s).mul (bB.continuousAt.tendsto.comp Uv)
 have y:=t.mul_const c;simp only[bV,q0] at y;apply y.congr'
 filter_upwards[v,(lH c8).eventually_ge_atTop 1] with X Qg Uh
 have Ww:((H X:Z):W)≠0:=by exact_mod_cast(show H X≠0 by dsimp[H];omega)
 have Xc:(P X:W)≠0:=by exact_mod_cast ne_of_gt Qg
 change(((H X:O)/(P X):O):W)^s*(i9 (h:=H X) (az X):W)*c=_;simp only[<-dh,<-bb,i9,bO,bW,bS];dsimp only[az,H];dsimp only[H] at Ww;rw[kE];field_simp[Ww]
lemma R5{s h:Z}(a:o (s+1)->Z)(u:o (s+1)->o h) (x:u∈aW (λj=>(a j:D))):(λj:o s=>u j.castSucc)∈aW (λj:o s=>(a j.castSucc:D)):=by
 simp[aW,d0,dC,Q5] at x ⊢;exact x.comp (o.castSucc_injective s)
lemma LG{n s h:Z}(p:o n->o s) (a:o (s+1)->Z)(u:o (s+1)->o h) (v:u∈aW (λj=>(a j:D)))(i:o n):cW p (λj=>a j.castSucc) (λj=>u j.castSucc) i≠a (wF s)+(u (wF s):Z):=by
 intro x
 let z:cw (λj=>(a j:D)) u (p i).castSucc=cw (λj=>(a j:D)) u (wF s):=by
  dsimp[cW] at x;dsimp[cw];exact_mod_cast x
 let y:=(d0.mp v).2 z;exact o.castSucc_ne_last (p i) y
lemma D8{n s h:Z}(p:o n->o s) (y:AW p)(a:o (s+1)->Z)(u:o (s+1)->o h):Y6 ((a (wF s)+(u (wF s):Z):Z):D) (dn.image λi=>(cW p (λj=>a j.castSucc) (λj=>u j.castSucc) i:D))=
  dn.image (cw (λj=>(a j:D)) u):=by
 rw[z6 p y];ext x;simp[d2,d1,dC,Q5];constructor
 ·rintro(rfl | ⟨j,rfl⟩)
  ·exact⟨wF s,by simp[cw,Ax]⟩
  ·exact⟨j.castSucc,rfl⟩
 ·rintro⟨j,rfl⟩
  cases j using wH with
  | last=>left;simp[cw,Ax]
  | cast j=>exact Or.inr ⟨j,rfl⟩
lemma wN(k6:dQ){n s K:Z}{lam:O}(c8:0<lam)(p:o n->o s)(d:AW p) (a:Z->o (s+1)->Z) (r:∀ᶠ X:Z in bg,∀j,a X j<=K*aD lam X) (F:(o n->O)->O)(Z9:O) (i7:0<=Z9)(jZ:Z9<1/2)(cD:eo F Z9)
 (z:Zc (λv:hG O (o n)=>(F (fQ v):W)))(y:G O ∞ (λv:hG O (o n)=>(F (fQ v):W)))(M:O)(hM:0<=M)(R:∀v,(∀i,0<=v i)->|F v|<=M):bf (λX:Z=>∑u∈aW (h:=aD lam X) (λj=>(a X j:D)),(Zk X (λm=>aO X F m
   (cW p (λj=>a X j.castSucc) (λj=>u j.castSucc))*Zg (m+(a X (wF s)+(u (wF s):Z)))):W)/(P X:W)) bg
  (𝓝 ((lam:W)^(s+1)*dD (bU (aR (o n))
    (λv=>(F (fQ v):W)) z y) (dM (λi=>((p i).val:D))))):=by
 let B:=dM (λi=>((p i).val:D))
 let c:=dD (bU (aR (o n)) (λv=>(F (fQ v):W)) z y) B
 let H:=aD lam;let az:=λX j=>(a X j:D)
 let f:=λX (u:o (s+1)->o (H X))=>(Zk X (λm=>aO X F m (cW p (λj=>a X j.castSucc) (λj=>u j.castSucc))*Zg (m+(a X (wF s)+(u (wF s):Z)))):W)/(P X:W)
 let g:=λX (u:o (s+1)->o (H X))=>(g9 (dn.image (cw (az X) u)):W)*c
 let A:(0:O)<(K+1:Z)*lam:=q2 (by positivity) c8
 let U:∀ᶠ X:Z in bg,(((K+1)*H X:Z):O)<=((K+1:Z):O)*lam*(P X)^(1:O):=by
  filter_upwards[bh 2] with X x
  simpa[eB,ew,ks] using
   kw (kF c8.le x) (eC (K+1))
 obtain⟨E,T,S⟩:=zV k6 F Z9 i7 jZ cD
  z y M hM R B (Dr _) s 2 (by omega)
  (qg p d) (λX=>(K+1)*H X) A U
 let e:∀ᶠ X:Z in bg,0<P X:=by
  filter_upwards[bh 2] with X x
  exact b9 x
 let TU:∀ᶠ X in bg,∀u∈aW (az X),‖(P X:W)^(s+1)*f X u-g X u‖<=E X:=by
  filter_upwards[S,r,e,n5 c8.le (2*(K+1))]
   with X x Q Qg TJ
  intro u b;have w (j:o (s+1)):a X j+(u j:Z)<=(K+1)*H X:=by let hi:=(u j).isLt;let t:=Q j;dsimp[H] at hi;dsimp[H];rw[Ĵ,qn];omega
  let q:=x (cW p (λj=>a X j.castSucc) (λj=>u j.castSucc)) (xT p _ _ (R5 (a X) u b)) (a X (wF s)+(u (wF s):Z)) (w (wF s)) (LG p (a X) u b) ((K+1)*H X) (λi=>w (p i).castSucc) (w (wF s))
   (by simpa[ĭ] using TJ)
  rw[D8 p d] at q;let Xc:(P X:W)≠0:=mod_cast ne_of_gt Qg
  convert q using 1;dsimp[f,g,c,az];congr 1;rw[qy];field_simp
 let he:=sI (s+1) H az (λX=>P X) E lam f g
  e (oP c8.le) T TU
 let l:bf (λX=>(∑u∈aW (az X),g X u)/(P X:W)^(s+1))
  bg (𝓝 ((lam:W)^(s+1)*c)):=by
  simpa[g,az,H,<-dh] using Kr c8 a r c
 let t:=he.add l;simp[u4,uJ] at t;exact t
def iF{x:Type*}[Y x](r:Zb x):x->o (dp (Zq r)):=λi=>B1 (Zq r) (f2 r i)
lemma k4{x:Type*}[Y x](r:Zb x):AW (iF r):=by
 intro j;obtain⟨i,y⟩:=Zq.mk_surjective ((B1 (Zq r)).symm j);refine⟨i,?_⟩;simp[iF,y,hC.apply_symm_apply]
lemma j5{n:Z}(r:Zb (o n))(h a:Z) (b:{b // b∈eW (y:=o h) r}):cW (iF r) (λ_=>a)
  (jF r h a b).val=(λi=>a+(b.val i:Z)):=by
 funext i;simp[cW,iF,Mz,ui];rfl
def bR{n:Z}(e:ue (o n)):o (n+n)->o n:=w0 id e
lemma wO{n:Z}(e:ue (o n))(r:o n){K:Type*}[h7 K](w:o (n+n)->K):(∑i∈dn.filter (λi=>bR e i=r),w i)=w (r.castAdd n)+w ((e.symm r).natAdd n):=by
 rw[dc,wV];simp[bR,<-hC.eq_symm_apply]
@[simp] lemma vh {n:Z} (e:ue (o n)) (r:o n):(dn.filter λi=>bR e i=r).card=2:=by
 simpa using wO e r (λ_=>(1:Z))
lemma qM{n:Z}(e:ue (o n))(r:o n):@N.filter (o (n+n)) (λi=>bR e i=r) (λ_=>Classical.propDecidable _) dn =dn.filter (λi=>bR e i=r):=by
 ext i;simp[d0,dC,Q5]
lemma OD{n:Z}(e:ue (o n))(w:o (n+n)->W):gJ (cP (bR e) dn) w =(∏i,w i)*(∏i:o n,(w (i.castAdd n)+w ((e.symm i).natAdd n))⁻¹):=by
 rw[u7 (bR e) dn (λi=>dC _) (by intro r _;rw[qM,vh])]
 simp[qM,vh,N.filter_true,wO]
def l7{n:Z}(e:ue (o n))(i:o n):hG O (o (n+n)):=pl (i.castAdd n) 1+pl ((e.symm i).natAdd n) 1
lemma BL{n:Z}(e:ue (o n))(i:o n)(u:hG O (o (n+n))):cO (aR (o (n+n))) (l7 e i) u =cV (u (i.castAdd n))+cV (u ((e.symm i).natAdd n)):=by
 unfold l7;simp[cO,map_add,inner_add_right,nd,oq]
 simp[cV,pm];ring
lemma P7{n:Z}(e:ue (o n))(i:o n):0<aR (o (n+n)) (l7 e i):=by
 have h:=jk bc (BL e i 0);simp only[Er,bA,Qj] at h;rw[h];norm_num
lemma qN{n:Z}(e:ue (o n))(y:o n->O):(jt (l7 e) y).ofLp=w0 y (y ∘ e):=by
 ext i;cases i using w1 with
 | left i=>simp[jt,l7,pz,dR,u2,Pi.single_apply,dP,z4]
 | right i=>
  have z (x:o n):i=e.symm x↔x=e i:=by
   constructor
   ·intro h;rw[h];simp
   ·intro h;rw[h];simp
  simp[jt,l7,pz,dR,u2,Pi.single_apply,dP,NV,z]
lemma xW{n:Z}(e:ue (o n)) (F:hG O (o (n+n))->W)(z:Zc F)(x:G O ∞ F):dD (bU (aR (o (n+n))) F z x) (cP (bR e) dn)=∫y,dL (e9 (o (n+n))) F (jt (l7 e) y)
   ∂c9 (o n):=by
 rw[<-pD (aR (o (n+n))) (e9 (o (n+n))) F z x (l7 e) (P7 e)]
 unfold dD;apply du
 filter_upwards[] with u
 rw[eD,OD,lD];simp[BL,ks]
lemma z8{n:Z}(e:ue (o n)){x:O} (f:(o n->O)->O)(j:Zc f)(w:G O ∞ f) (u:uI f⊆aP n x)(r:g3 f) (g:Zc (λv:hG O (o (n+n))=>(aE (x+x) (aY f f) (fQ v):W)))
 (c:G O ∞ (λv:hG O (o (n+n))=>(aE (x+x) (aY f f) (fQ v):W))):dD (bU (aR (o (n+n))) (λv=>(aE (x+x) (aY f f) (fQ v):W)) g c)
  (cP (bR e) dn)=(fG f:W):=by
 rw[xW]
 let b:(∫y,dL (e9 (o (n+n))) (λv:hG O (o (n+n))=>(aE (x+x) (aY f f) (fQ v):W)) (jt (l7 e) y)
  ∂c9 (o n))=∫y,(f y^2:W) ∂c9 (o n):=by
  apply du;rw[jh]
  filter_upwards[dt (J8x.pi U9 (λ_ _=>kr))] with y z
  rw[m7 (x+x) (aY f f) (bF f f j j) (bZ f f w w) (d9 f f u u)]
  ·rw[qN,jN,r,u0]
   simp[bQ]
  ·intro i
   rw[qN];cases i using w1 with
   | left i=>simpa using(z i (BC i)).le
   | right i=>simpa using(z (e i) (BC (e i))).le
 rw[b];simp_rw[<-bW];rw[WA,jh]
 congr 1;unfold fG;apply zZ;intro y z;let t:f y=0:=by by_contra d;exact z (λi _=>(u (YO f d)).1 i)
 simp[t]
def Ri{x y:Type*}(e:ue x):(x->y)≃(x->y) where
 toFun f:=f ∘ e
 invFun f:=f ∘ e.symm
 left_inv f:=by funext i;simp
 right_inv f:=by funext i;simp
lemma oQ{n:Z}{t:Type*} (a b:o n->t)(v:dq b)(u:ZB a=ZB b):∃e:ue (o n),b=a ∘ e:=by
 let w:∀i,∃j,a j=b i:=by intro i;have:b i∈ZB a:=u.symm ▸ ą i;exact this
 choose e x using w
 let z:dq e:=by intro i j y;apply v;rw[<-x i,<-x j,y]
 exact⟨ug e ⟨z,Finite.surjective_of_injective z⟩,by funext i;exact(x i).symm⟩
def cE{n:Z}(X h a:Z) (F:(o n->O)->O)(k:Zb (o n)->O)(m:Z):O:=∑b:o n->o h,k (uu b)*aO X F m (λi=>a+(b i:Z))
def bC{n p:Z} (k:Zb (o n)->O)(l:Zb (o p)->O):Zb (o (n+p))->O:=λr=>k (ut (w5 p) r)*l (ut (w4 n) r)
@[simp] lemma Dz {n p:Z} {α:Type*} (b:o n->α) (c:o p->α):ut (w5 p) (uu (w0 b c))=uu b:=by
 apply uv;intro i j;change w0 b c (i.castAdd p)=w0 b c (j.castAdd p)↔b i=b j;simp[wG]
@[simp] lemma Bj {n p:Z} {α:Type*} (b:o n->α) (c:o p->α):ut (w4 n) (uu (w0 b c))=uu c:=by
 apply uv;intro i j;change w0 b c (i.natAdd n)=w0 b c (j.natAdd n)↔c i=c j;simp[wE]
lemma TG{X:Z}(x:X≠0)(c:O):Zk X (λ_=>c)=c:=by unfold Zk;simp[dX,ı,qj];rw[show 2*X-X=X by omega];simp[x]
def aF(n:Z)(r:Zb (o n)):O:=if r=⊥ then ((fL n):O)⁻¹ else 0
def dG{n:Z}(e:ue (o n)):Zb (o (n+n)):=uu (bR e)
@[simp] lemma Ew {n:Z} (e:ue (o n)):ut (w5 n) (dG e)=⊥:=by
 apply uv;intro i j;change bR e (i.castAdd n)=bR e (j.castAdd n)↔i=j;simp[bR]
@[simp] lemma DB {n:Z} (e:ue (o n)):ut (w4 n) (dG e)=⊥:=by
 apply uv;intro i j;change bR e (i.natAdd n)=bR e (j.natAdd n)↔i=j;simp[bR]
lemma LI{n:Z}:dq (@dG n):=by
 intro e f y;apply hC.ext;intro i;let x:(dG e) ((e i).castAdd n) (i.natAdd n):=by change bR e ((e i).castAdd n)=bR e (i.natAdd n);simp[bR]
 rw[y] at x;change bR f ((e i).castAdd n)=bR f (i.natAdd n) at x;simpa[bR] using x
lemma rJ{n:Z}(e:ue (o n)):dp (Zq (dG e))=n:=by
 let x:AW (bR e):=by intro j;exact⟨j.castAdd n,by simp[bR]⟩
 let eqv:Zq (dG e)≃ o n:=Zb.quotientKerEquivOfSurjective (bR e) x
 exact(N7 eqv).trans (Ar n)
lemma wP{u v:Type*}(f:u->v):uu f=⊥↔dq f:=by
 constructor
 ·intro h x y z
  change(uu f) x y at z;rw[h] at z;exact z
 ·intro h
  apply uv;intro x y;exact h.eq_iff
lemma jS{m n:Z}(r:Zb (o (m+n))) (h:ut (w5 n) r=⊥):dq (λi:o m=>bT r (i.castAdd n)):=by
 apply(wP _).mp
 let x:uu (λi:o m=>bT r (i.castAdd n))=ut (w5 n) (uu (bT r)):=rfl
 rw[x,n6,h]
lemma jO{m n:Z}(r:Zb (o (m+n))) (h:ut (w4 m) r=⊥):dq (λi:o n=>bT r (i.natAdd m)):=by
 apply(wP _).mp
 let x:uu (λi:o n=>bT r (i.natAdd m))=ut (w4 m) (uu (bT r)):=rfl
 rw[x,n6,h]
lemma BT{m n:Z}{x:Type*}(a:o m->x)(b:o n->x)(z:dq a)(u:dq b)(y:ZB a=ZB b):m=n:=by
 let e:o m≃ o n:=(ul a z).trans ((hC.setCongr y).trans (ul b u).symm)
 simpa using N7 e
lemma Ez{n:Z}(r:Zb (o (n+n))) (x:ut (w5 n) r=⊥) (y:ut (w4 n) r=⊥) (z:ZB (λi:o n=>bT r (i.castAdd n))=ZB (λi:o n=>bT r (i.natAdd n))):∃e:ue (o n),r=dG e:=by
 let a:=λi:o n=>bT r (i.castAdd n)
 let b:=λi:o n=>bT r (i.natAdd n);let u:dq a:=jS r x;let v:dq b:=jO r y;obtain⟨e,w⟩:=oQ a b v z;refine⟨e,?_⟩;rw[<-n6 r]
 let j:bT r=a ∘ bR e:=by
  funext i;cases i using w1 with
  | left i=>simp[a,bR]
  | right i=>simpa[b,bR] using jl w i
 rw[j,G7 _ _ u];rfl
lemma OH{n:Z}(e:ue (o n)):j4 (dG e)=cP (bR e) dn:=by
 have z:dn.image (bR e)=dn:=by ext j;simp only[d1,dC,Q5,Kl];exact⟨j.castAdd n,by simp[bR]⟩
 rw[<-z];unfold j4 dM;ext S;simp only[dK]
 have y (i j:o (n+n)):(bT (dG e) i:D)=(bT (dG e) j:D)↔bR e i=bR e j:=by
  change(uu (λx=>(bT (dG e) x:D))) i j↔(dG e) i j
  rw[NY]
 simp_rw[y]
lemma DG{n:Z}(c:W)(A:Zb (o (n+n))->W) (y:∀r,r∉ZB (@dG n)->A r=0) (x:∀e:ue (o n),A (dG e)=c):(∑r,A r)=((fL n):W)*c:=by
 calc
  _=∑r∈dn.image (@dG n),A r:=by symm;apply dl (FW _);intro r _ z;apply y r;rintro⟨e,rfl⟩;exact z (FO _ (dC e))
  _=∑e:ue (o n),A (dG e):=dd (λ_ _ _ _ h=>LI h)
  _=_:=by simp[x,Tw]
lemma g6{n:Z}(F:(o n->O)->O)(x:Zc F):Zc (λv:hG O (o n)=>(F (fQ v):W)):=(x.comp_isClosedEmbedding (pj (o n) O).toHomeomorph.isClosedEmbedding).comp_left
  X8
lemma iQ{n:Z}(F:(o n->O)->O)(x:G O ∞ F):G O ∞ (λv:hG O (o n)=>(F (fQ v):W)):=bN.contDiff.comp (x.comp (pj (o n) O).contDiff)
def dW{n:Z}(x:O)(f:(o n->O)->O) (y:Zc f)(z:G O ∞ f)(r:Zb (o n)):W:=dD (bU (aR (o n)) (λv=>(aE x f (fQ v):W)) (g6 _ (f7 x f y)) (iQ _ (gN x f y z))) (j4 r)
lemma vk{m n:Z}{y:O} (f:(o m->O)->O)(g:(o n->O)->O) (z:Zc f)(u:Zc g) (v:G O ∞ f)(w:G O ∞ g) (t:uI f⊆aP m y)(j:uI g⊆aP n y) (r:Zb (o (m+n))) (l:ut (w5 n) r=⊥)(Q:ut (w4 m) r=⊥)
 (e:ZB (λi:o m=>bT r (i.castAdd n))≠ZB (λi:o n=>bT r (i.natAdd m))):dW (y+y) (aY f g)
  (bF f g z u) (bZ f g v w) r=0:=by
 let a:=λi:o m=>bT r (i.castAdd n)
 let b:=λi:o n=>bT r (i.natAdd m);let c:=jS r l;let d:=jO r Q;let q:w0 a b=bT r:=by funext i;cases i using w1 <;> simp[a,b]
 let VY:j4 r=cP (w0 a b) (dn.image (w0 a b)):=by
  unfold j4 dM;ext S;simp[dK,q,Ĥ]
 unfold dW;rw[VY]
 convert mL f g z u v w t j a b c d e (g6 _ (f7 _ _ (bF f g z u))) (iQ _ (gN _ _ (bF f g z u) (bZ f g v w))) using 1
 congr 2;ext x;simp
lemma MJ{n:Z}{x:O} (f:(o n->O)->O)(z:Zc f)(y:G O ∞ f) (v:uI f⊆aP n x)(u:g3 f) (e:ue (o n)):dW (x+x) (aY f f) (bF f f z z) (bZ f f y y) (dG e)=(fG f:W):=by
 unfold dW;rw[OH];exact z8 e f z y v u _ _
lemma qW{n:Z}{x:O}(lam:O) (f:(o n->O)->O)(z:Zc f)(y:G O ∞ f) (v:uI f⊆aP n x)(j:g3 f):(∑r:Zb (o (n+n)),(bC (aF n) (aF n) r:W)*((lam:W)^dp (Zq r)*dW (x+x) (aY f f) (bF f f z z) (bZ f f y y) r))=
  (Yy lam n*fG f:W):=by
 let A:=λr:Zb (o (n+n))=>(bC (aF n) (aF n) r:W)*((lam:W)^dp (Zq r)*dW (x+x) (aY f f) (bF f f z z) (bZ f f y y) r)
 have q:∀r,r∉ZB (@dG n)->A r=0:=by
  intro r g;by_cases w:ut (w5 n) r=⊥
  ·by_cases u:ut (w4 n) r=⊥
   ·have t:ZB (λi:o n=>bT r (i.castAdd n))≠ZB (λi:o n=>bT r (i.natAdd n)):=by
     intro c;obtain⟨e,rfl⟩:=Ez r w u c;exact g ⟨e,rfl⟩
    simp only[A,vk f f z z y y v v r w u t,qD]
   ·simp only[A,bC,aF,kX u,qD,X8,uL]
  ·simp only[A,bC,aF,kX w,uL,X8]
 have b:∀e:ue (o n),A (dG e)=(((fL n):W)⁻¹)^2*((lam:W)^n*(fG f:W)):=by
  intro e
  simp only[A,bC,Ew,DB,aF,↓reduceIte,bQ,EP,bS,rJ,MJ f z y v j e,u0]
 have d:=DG _ A q b;change(∑r,A r)=_;rw[d];have a:((fL n):W)≠0:=by exact_mod_cast n.factorial_ne_zero
 simp only[Yy,bO,bW,bS];field_simp
lemma rO{m n:Z}(t:m≠n){x:O}(lam:O) (f:(o m->O)->O)(g:(o n->O)->O) (w:Zc f)(j:Zc g) (u:G O ∞ f)(v:G O ∞ g) (c:uI f⊆aP m x)(e:uI g⊆aP n x):(∑r:Zb (o (m+n)),(bC (aF m) (aF n) r:W)*
   ((lam:W)^dp (Zq r)*dW (x+x) (aY f g)
    (bF f g w j) (bZ f g u v) r))=0:=by
 apply da;intro r _;by_cases y:ut (w5 n) r=⊥
 ·by_cases z:ut (w4 m) r=⊥
  ·have d:ZB (λi:o m=>bT r (i.castAdd n))≠ZB (λi:o n=>bT r (i.natAdd m)):=by
    intro b
    exact t (BT _ _ (jS r y) (jO r z) b)
   rw[vk f g w j u v c e r y z d,qD,qD]
  ·simp only[bC,aF,kX z,qD,X8,uL]
 ·simp only[bC,aF,kX y,uL,X8]
lemma mJ{n:Z}{y:O} (f:(o n->O)->O)(u:uI f⊆aP n y) (r:g3 f)(e:ue (o n)) (v:o n->O)(t:∀i,0<=v i):aE y f (v ∘ e)=aE y f v:=by
 change aE y f (λi=>v (e i))=aE y f v;rw[fF y f u _ (λi=>t (e i)),fF y f u _ t]
 let q:=nN (λ_:o n=>O) e.symm;let d:MeasurePreserving q z2 z2:=volume_measurePreserving_piCongrLeft (λ_:o n=>O) e.symm
 have TW (x:o n->O):q x=x ∘ e:=by funext i;simp[q,nK,hC.piCongrLeft_apply]
 let c:q ⁻¹' {x:o n->O | ∀i,v (e i)<=x i}={x:o n->O | ∀i,v i<=x i}:=by
  ext x;simp[Ġ,KM,TW,Aq];constructor
  ·intro h i
   simpa using h (e.symm i)
  ·intro h i
   exact h (e i)
 let w:=d.integral_comp' (λx=>({x:o n->O | ∀i,v (e i)<=x i}).indicator f x)
 let W2:(λx=>({x:o n->O | ∀i,v (e i)<=x i}).indicator f (q x))=({x:o n->O | ∀i,v i<=x i}).indicator f:=by
  funext x
  let g:(∀i,v (e i)<=q x i)↔∀i,v i<=x i:=by
   simpa[Ġ,KM] using (hW.ext_iff.mp c x)
  let j:q x∈{x:o n->O | ∀i,v (e i)<=x i}↔x∈{x:o n->O | ∀i,v i<=x i}:=g;by_cases z:x∈{x:o n->O | ∀i,v i<=x i}
  ·rw[Av (j.mpr z),Av z,TW,r]
  ·rw[At (λh=>z (j.mp h)),At z]
 rw[W2,zM (by measurability),zM (by measurability)] at w;exact w.symm
lemma qz{n X m:Z}(y:2<=X) (F:(o n->O)->O) (x:∀(e:ue (o n)) v,(∀i,0<=v i)->F (v ∘ e)=F v) (e:ue (o n))(b:o n->Z):aO X F m (b ∘ e)=aO X F m b:=by
 unfold aO;symm;apply zl (Ri e)
 ·intro d
  simp[Qf,Ri,hC.coe_fn_mk,Aq];exact e.surjective.forall
 ·intro d z
  change aV X F d=aV X F (d ∘ e);unfold aV
  let w:∀i,0<d i:=λi=>FP ((Qf.mp z) i);let u:e6 X (d ∘ e)=(e6 X d) ∘ e:=rfl;rw[u,x e _ (kP y w)];congr 1;exact(Ņ e _ _ (λ_=>rfl)).symm
def cQ{h n:Z} (S:{S:N (o h) // S.card=n}):o n ↪ o h:=S.1.orderEmbOfFin S.2 |>.toEmbedding
lemma qA{h n:Z}(S:{S:N (o h) // S.card=n}):dn.image (cQ S)=S.1:=by
 ext x;simp[d1,dC,Q5];constructor
 ·rintro⟨i,rfl⟩
  exact(S.1.orderIsoOfFin S.2 i).2
 ·intro y
  refine⟨(S.1.orderIsoOfFin S.2).symm ⟨x,y⟩,?_⟩;change((S.1.orderIsoOfFin S.2) ((S.1.orderIsoOfFin S.2).symm ⟨x,y⟩)).val=x;simp
lemma yA{n:Z}(f:(o (n+1)->O)->O) (e:Zc f)(z:G O ∞ f):G O ∞ (f8 f):=by
 let K:=(λv:o (n+1)->O=>-v (wF n)) '' uI f;let j:Us K:=e.isCompact.image (BO _ |>.neg);let g:(o n->O)->O->O:=λt u=>f (w3 t (-u))
 let w:∀t u,t∈(ļ:hW (o n->O))->u∉K->g t u=0:=by intro t u _ q;by_contra b;apply q;refine⟨w3 t (-u),YO f b,?_⟩;simp
 let y:G O ∞ (λp:(o n->O)×O=>(w3 p.1 (-p.2):o (n+1)->O)):=by
  apply UE.mpr;intro i;cases i using wH with
  | last=>simpa using contDiff_snd.neg
  | cast i=>simpa[dr] using(Jp O O i).comp contDiff_fst
 let d:=MeasureTheory.contDiffOn_convolution_right_with_param (μ:=z2) (Yu.mul O O) isOpen_univ j w (f:=λ_:O=>(1:O)) (jn.locallyIntegrable) (z.comp y).contDiffOn
 let r:G O ∞ (λp:(o n->O)×O=>((λ_:O=>(1:O)) ⋆[Yu.mul O O,z2] g p.1) p.2):=by
  rwa [hW.univ_prod_univ,contDiffOn_univ] at d
 let H:=r.comp (contDiff_id.prodMk (jm (c:=(0:O))))
 change G O ∞ (λx=>∫t:O,f (w3 x t));simpa[dr,convolution_def,Yu.mul_apply',qn,zero_sub,g,FG,f8,id_eq] using H
lemma pL{n:Z}(f:(o (n+1)->O)->O) (y:Zc f):uI (f8 f)⊆
  (λv:o (n+1)->O=>λi:o n=>v i.castSucc) '' uI f:=by
 let z:=y.isCompact.image (Jr (λi:o n=>BO i.castSucc));apply jj _ z.isClosed;intro t j;by_contra w;apply j;unfold f8;apply integral_eq_zero_of_ae
 filter_upwards[] with u
 by_contra x;exact w ⟨w3 t u,YO f x,by ext i;simp⟩
lemma wQ{n:Z}(f:(o (n+1)->O)->O)(x:Zc f):Zc (f8 f):=by
 exact(x.isCompact.image (Jr (λi:o n=>BO i.castSucc))).of_isClosed_subset (Hw _) (pL f x)
lemma lN{n:Z}{x:O} (f:(o (n+1)->O)->O)(z:Zc f) (u:uI f⊆aP (n+1) x):uI (f8 f)⊆aP n x:=by
 intro t w;obtain⟨v,j,rfl⟩:=pL f z w
 let y:=u j;refine⟨λi=>y.1 i.castSucc,?_⟩;let e:qB v=qB (λi:o n=>v i.castSucc)+v (wF n):=by exact we (λi=>v i)
 let r:=y.1 (wF n);linarith[y.2]
def N6{n:Z}(e:ue (o n)):ue (o (n+1)):=Ad.symm.trans ((uh e (uj (o 1))).trans Ad)
@[simp] lemma Uz {n:Z} (e:ue (o n)) (i:o n):N6 e i.castSucc=(e i).castSucc:=by
 change Ad ((uh e (uj (o 1))) (Ad.symm (w5 1 i)))=w5 1 (e i)
 simp
@[simp] lemma Vh {n:Z} (e:ue (o n)):N6 e (wF n)=wF n:=by
 change Ad ((uh e (uj (o 1))) (Ad.symm (w4 n (0:o 1))))=w4 n (0:o 1)
 simp
lemma Ju{n:Z}(f:(o (n+1)->O)->O)(y:g3 f):g3 (f8 f):=by
 intro e t;unfold f8;apply du
 filter_upwards[] with u
 let x:w3 (t ∘ e) u=(w3 t u:o (n+1)->O) ∘ N6 e:=by ext i;cases i using wH <;> simp
 rw[x,y]
lemma M7{n:Z}(v:o n->O):Measure.pi (λi=>z2.restrict (Ici (v i)))=z2.restrict (Ici v):=by
 rw[<-Measure.restrict_pi_pi];congr 1;ext x;simp
lemma RK{n:Z}(v:o (n+1)->O) (f:(o (n+1)->O)->O)(r:zD f (Ici v)):(∫x in Ici v,f x)=∫y in Ici (λi:o n=>v i.castSucc),∫a in Ici (v (wF n)),f (w3 y a):=by
 let e:=nM (λ_:o (n+1)=>O) (wF n)
 let j:=measurePreserving_piFinSuccAbove (λi:o (n+1)=>z2.restrict (Ici (v i))) (wF n)
 let z:∀p:O×(o n->O),e.symm p=w3 p.2 p.1:=by intro p;simp[e,nG,wj]
 let t:ds f (Measure.pi (λi=>z2.restrict (Ici (v i)))):=by rw[M7];exact r
 let u:=j.symm.integral_comp' f;let w:=(j.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr t
 dsimp[e] at z;simp[o.succAbove_last_apply,z,dr,M7] at u w;rw[<-u];exact integral_prod_symm _ w
lemma Ec{n:Z}{x:O} (f:(o (n+1)->O)->O)(z:Zc f) (j:G O ∞ f)(y:uI f⊆aP (n+1) x) (v:o n->O)(u:∀i,0<=v i):aE x f (w3 v 0)=aE x (f8 f) v:=by
 let w:=lN f z y;rw[fF x f y,fF x _ w _ u]
 ·rw[RK _ _ (j.continuous.integrable_of_hasCompactSupport z).integrableOn]
  simp[wK,wR];apply dx HG;intro t _;exact(vX (λ_ h=>(y (YO f h)).1) t).symm
 ·intro i
  cases i using wH <;> simp[u]
def mO(f:(j:Z)->(o j->O)->O) (j:Z)(t:o j->O):O:=f j t+f8 (f (j+1)) t
lemma dN.all_properties{x:O}{k:Z}{f:(j:Z)->(o j->O)->O}(y:dN x k f)(j:Z):G O ∞ (f j)/\Zc (f j)/\uI (f j)⊆aP j x/\g3 (f j):=by
 by_cases z:j<=k
 ·exact y.2.1 j z
 ·rw[y.2.2 j (by omega)]
  refine⟨jm,Zc.zero,by simp,?_⟩;intro e v;rfl
lemma pN{y:O}{k:Z}{f:(j:Z)->(o j->O)->O}(x:dN y k f):dN y k (mO f):=by
 refine⟨x.1,?_,?_⟩
 ·intro j _
  obtain⟨w,u,r,Xd⟩:=x.all_properties j;obtain⟨c,z,d,g⟩:=x.all_properties (j+1);refine⟨w.add (yA _ z c),u.add (wQ _ z),?_,?_⟩
  ·exact(Tr (f j) (f8 (f (j+1)))).trans
    (py r (lN _ z d))
  ·intro e v
   exact congrArg₂ (·+·) (Xd e v) (Ju _ g e v)
 ·intro j a
  let b:=x.2.2 j a;let q:=x.2.2 (j+1) (by omega);ext t;simp[mO,b,q]
lemma qZ{n:Z}(e:ue (o n)){x:O} (f:(o n->O)->O)(j:Zc f)(w:G O ∞ f) (u:uI f⊆aP n x)(r:∀y,f (y ∘ e)=f y) (g:Zc (λv:hG O (o (n+n))=>(aE (x+x) (aY f f) (fQ v):W)))
 (c:G O ∞ (λv:hG O (o (n+n))=>(aE (x+x) (aY f f) (fQ v):W))):dD (bU (aR (o (n+n))) (λv=>(aE (x+x) (aY f f) (fQ v):W)) g c)
  (cP (bR e) dn)=(fG f:W):=by
 rw[xW]
 let b:(∫y,dL (e9 (o (n+n))) (λv:hG O (o (n+n))=>(aE (x+x) (aY f f) (fQ v):W)) (jt (l7 e) y)
  ∂c9 (o n))=∫y,(f y^2:W) ∂c9 (o n):=by
  apply du;rw[jh]
  filter_upwards[dt (J8x.pi U9 (λ_ _=>kr))] with y z
  rw[m7 (x+x) (aY f f) (bF f f j j) (bZ f f w w) (d9 f f u u)]
  ·rw[qN,jN,r,u0]
   simp[bQ]
  ·intro i
   rw[qN];cases i using w1 with
   | left i=>simpa using(z i (BC i)).le
   | right i=>simpa using(z (e i) (BC (e i))).le
 rw[b];simp_rw[<-bW];rw[WA,jh]
 congr 1;unfold fG;apply zZ;intro y z;let t:f y=0:=by by_contra d;exact z (λi _=>(u (YO f d)).1 i)
 simp[t]
lemma Ql{n d:Z}(f:(o n->O)->O)(g:(o d->O)->O):fG (aY f g)=fG f*fG g:=by
 unfold fG
 rw[<-(mK n d).integral_comp (kR n d).measurableEmbedding]
 simp[sw,jN,q3];rw[Measure.volume_eq_prod];exact integral_prod_mul (λx=>f x^2) (λy=>g y^2)
def lT{n:Z}(e:ue (o n))(d:Z):ue (o (n+d)):=Ad.symm.trans ((uh e (uj (o d))).trans Ad)
@[simp] lemma M8 {n d:Z} (e:ue (o n)) (i:o n):lT e d (i.castAdd d)=(e i).castAdd d:=by
 simp[lT]
@[simp] lemma LO {n d:Z} (e:ue (o n)) (i:o d):lT e d (i.natAdd n)=i.natAdd n:=by
 simp[lT]
lemma LQ{n d:Z}(e:ue (o n)) (f:(o n->O)->O)(g:(o d->O)->O) (x:∀y,f (y ∘ e)=f y)(v:o (n+d)->O):aY f g (v ∘ lT e d)=aY f g v:=by
 simp only[aY,Aq,M8,LO];congr 1;exact x (λi=>v (i.castAdd d))
def kD{n:Z}{x:Type*}(a:o n->x)(d:Z):o (n+d)->x ⊕ o d:=w0 (fE ∘ a) QU.inr
@[simp] lemma zE {n d:Z} {α:Type*} (a:o n->α) (i:o n):kD a d (i.castAdd d)=fE (a i):=by simp[kD]
@[simp] lemma wS {n d:Z} {α:Type*} (a:o n->α) (i:o d):kD a d (i.natAdd n)=QU.inr i:=by simp[kD]
lemma Ak{n:Z}{y:Type*}(a:o n->y)(d:Z)(x:dq a):dq (kD a d):=by
 intro i j h
 cases i using w1 <;> cases j using w1 <;>
  simp[zE,wS,QU.inl.injEq,QU.inr.injEq,fB,fC] at h
 ·exact jk (w5 d) (x h)
 ·exact jk (w4 n) h
lemma OJ{n p:Z}{y:Type*}(a:o n->y)(b:o p->y) (d:Z)(v:ZB a≠ZB b):ZB (kD a d)≠ZB (kD b d):=by
 intro w;apply v;ext x
 let z:∀ {n:Z} (a:o n->y),fE x∈ZB (kD a d)↔x∈ZB a:=by
  intro n a;constructor
  ·rintro⟨i,u⟩
   cases i using w1 with
   | left i=>exact⟨i,by simpa using u⟩
   | right i=>simp at u
  ·rintro⟨i,rfl⟩;exact⟨i.castAdd d,by simp⟩
 rw[<-z a,<-z b,w]
def j8{n p:Z}(r:Zb (o (n+p)))(d:Z):o ((n+d)+(p+d))->Z ⊕ o d:=w0 (kD (λi:o n=>bT r (i.castAdd p)) d) (kD (λi:o p=>bT r (i.natAdd n)) d)
def kN{n p:Z}(r:Zb (o (n+p)))(d:Z):N (N (o ((n+d)+(p+d)))):=by
 exact cP (j8 r d) (dn.image (j8 r d))
lemma zF{n d:Z}(i:o n)(j:o d):i.castAdd d≠j.natAdd n:=by intro h;let x:=jk wn h;simp[wZ,wi] at x;let y:=i.isLt;omega
lemma Jx{n d:Z}(i:o d)(j:o n):i.natAdd n≠j.castAdd d:=(zF j i).symm
lemma MO{n d:Z}(e:ue (o n)):kN (n:=n) (p:=n) (dG e) d=cP (bR (lT e d)) dn:=by
 let y:=wL (j8 (n:=n) (p:=n) (dG e) d) (bR (lT e d))
 let z:∀i j,j8 (n:=n) (p:=n) (dG e) d i=j8 (n:=n) (p:=n) (dG e) d j↔bR (lT e d) i=bR (lT e d) j:=by
  intro i j
  have u (i j:o (n+n)):bT (dG e) i=bT (dG e) j↔bR e i=bR e j:=by
   change(uu (bT (dG e))) i j↔_;rw[n6];rfl
  cases i using w1 <;> cases j using w1 <;>
   simp[j8,wG,wE,bR] <;>
   rename_i i j <;> cases i using w1 <;> cases j using w1 <;>
   simp[zE,wS,M8,LO,QU.inl.injEq,QU.inr.injEq,fB,fC,wo,wp,u,bR,wG,wE,Ł,hC.apply_eq_iff_eq,zF,Jx]
 let x:kN (dG e) d=cP (bR (lT e d))
   (dn.image (bR (lT e d))):=by
  ext S;simpa[kN,dK] using KJ.mp (y z) S
 rw[x];congr 1;ext i;simp[d1,dC,Q5,Kl];exact⟨i.castAdd (n+d),by simp[bR]⟩
def k5{n p d:Z}(f:(o n->O)->O) (g:(o p->O)->O)(w:(o d->O)->O):(o ((n+d)+(p+d))->O)->O:=aY (aY f w) (aY g w)
lemma jB{n p d:Z}(f:(o n->O)->O) (g:(o p->O)->O)(w:(o d->O)->O) (y:Zc f)(z:Zc g)(x:Zc w):Zc (k5 f g w):=bF _ _ (bF f w y x) (bF g w z x)
lemma m9{n p d:Z}(f:(o n->O)->O) (g:(o p->O)->O)(w:(o d->O)->O) (y:G O ∞ f)(z:G O ∞ g)(x:G O ∞ w):G O ∞ (k5 f g w):=bZ _ _ (bZ f w y x) (bZ g w z x)
def jQ{n p d:Z}(x sigma:O) (f:(o n->O)->O)(g:(o p->O)->O)(w:(o d->O)->O) (y:Zc f)(z:Zc g)(u:Zc w) (j:G O ∞ f)(t:G O ∞ g)(e:G O ∞ w) (r:Zb (o (n+p))):W:=dD (bU (aR (o ((n+d)+(p+d))))
  (λv=>(aE ((x+sigma)+(x+sigma)) (k5 f g w) (fQ v):W))
  (g6 _ (f7 _ _ (jB f g w y z u)))
  (iQ _ (gN _ _ (jB f g w y z u) (m9 f g w j t e)))) (kN r d)
lemma vq{n p d:Z}{y sigma:O} (f:(o n->O)->O)(g:(o p->O)->O)(w:(o d->O)->O) (v:Zc f)(j:Zc g)(z:Zc w) (t:G O ∞ f)(e:G O ∞ g)(u:G O ∞ w) (q:uI f⊆aP n y)(b:uI g⊆aP p y) (c:uI w⊆aP d sigma) (r:Zb (o (n+p)))
 (l:ut (w5 p) r=⊥)(Q:ut (w4 n) r=⊥)(a:ZB (λi:o n=>bT r (i.castAdd p))≠ZB (λi:o p=>bT r (i.natAdd n))):jQ y sigma f g w v j z t e u r=0:=by
 unfold jQ
 convert mL (aY f w) (aY g w) (bF f w v z) (bF g w j z) (bZ f w t u) (bZ g w e u) (d9 f w q c) (d9 g w b c) (kD _ d) (kD _ d) (Ak _ d (jS r l)) (Ak _ d (jO r Q)) (OJ _ _ d a)
  (g6 _ (f7 _ _ (jB f g w v j z)))
  (iQ _ (gN _ _ (jB f g w v j z) (m9 f g w t e u))) using 1
 congr 2;ext x;simp[kN,j8,dK]
lemma MQ{n d:Z}{u sigma:O} (f:(o n->O)->O)(w:(o d->O)->O) (x:Zc f)(v:Zc w) (z:G O ∞ f)(j:G O ∞ w) (g:uI f⊆aP n u)(c:uI w⊆aP d sigma) (r:g3 f)(e:ue (o n)):jQ u sigma f f w x x v z z j (dG e)=
  (fG f*fG w:W):=by
 unfold jQ;rw[MO]
 let t:=qZ (lT e d) (aY f w) (bF f w x v) (bZ f w z j) (d9 f w g c) (LQ e f w (λy=>r e y)) (g6 _ (f7 _ _ (jB f f w x x v))) (iQ _ (gN _ _ (jB f f w x x v) (m9 f f w z z j)))
 rw[Ql,bQ] at t;convert t using 1;rfl
def jK{n p:Z}(r:Zb (o (n+p)))(d:Z):o ((n+d)+(p+d))->o (dp (Zq r)+d):=w0 (w0 (λi:o n=>(iF r (i.castAdd p)).castAdd d) (w4 _))
  (w0 (λi:o p=>(iF r (i.natAdd n)).castAdd d) (w4 _))
lemma KD{n p:Z}(r:Zb (o (n+p)))(d:Z):AW (jK r d):=by
 intro i;cases i using w1 with
 | left i=>
  obtain⟨j,x⟩:=k4 r i;cases j using w1 with
  | left j=>exact⟨(j.castAdd d).castAdd (p+d),by simp[jK,x]⟩
  | right j=>exact⟨(j.castAdd d).natAdd (n+d),by simp[jK,x]⟩
 | right i=>exact⟨(i.natAdd n).castAdd (p+d),by simp[jK]⟩
lemma LW{n d:Z}{z sigma:O}(lam:O) (f:(o n->O)->O)(y:Zc f)(x:G O ∞ f) (t:uI f⊆aP n z)(b:g3 f) (w:(o d->O)->O)(v:Zc w)(u:G O ∞ w) (g:uI w⊆aP d sigma):(∑r:Zb (o (n+n)),(bC (aF n) (aF n) r:W)*
   ((lam:W)^dp (Zq r)*jQ z sigma f f w y y v x x u r))=(Yy lam n*fG f*fG w:W):=by
 let A:=λr:Zb (o (n+n))=>(bC (aF n) (aF n) r:W)*((lam:W)^dp (Zq r)*jQ z sigma f f w y y v x x u r)
 have R:∀r,r∉ZB (@dG n)->A r=0:=by
  intro r Q;by_cases c:ut (w5 n) r=⊥
  ·by_cases j:ut (w4 n) r=⊥
   ·have q:ZB (λi:o n=>bT r (i.castAdd n))≠ZB (λi:o n=>bT r (i.natAdd n)):=by
     intro a;obtain⟨e,rfl⟩:=Ez r c j a;exact Q ⟨e,rfl⟩
    simp only[A,vq f f w y y v x x u t t g r c j q,qD]
   ·simp only[A,bC,aF,kX j,qD,X8,uL]
  ·simp only[A,bC,aF,kX c,uL,X8]
 have S:∀e:ue (o n),A (dG e)=(((fL n):W)⁻¹)^2*((lam:W)^n*((fG f:W)*(fG w:W))):=by
  intro e
  simp only[A,bC,Ew,DB,aF,↓reduceIte,bQ,EP,bS,rJ,MQ f w y v x u t g b e,bQ,u0]
 have l:=DG _ A R S;change(∑r,A r)=_;rw[l];have H:((fL n):W)≠0:=by exact_mod_cast n.factorial_ne_zero
 simp only[Yy,bO,bW,bS];field_simp
lemma MY{m n d:Z}(b:m≠n){x sigma:O}(lam:O) (f:(o m->O)->O)(g:(o n->O)->O) (t:Zc f)(e:Zc g) (u:G O ∞ f)(v:G O ∞ g) (l:uI f⊆aP m x)(q:uI g⊆aP n x) (w:(o d->O)->O)(c:Zc w)(j:G O ∞ w) (a:uI w⊆aP d sigma):
 (∑r:Zb (o (m+n)),(bC (aF m) (aF n) r:W)*((lam:W)^dp (Zq r)*jQ x sigma f g w t e c u v j r))=0:=by
 apply da;intro r _;by_cases y:ut (w5 n) r=⊥
 ·by_cases z:ut (w4 m) r=⊥
  ·have Q:ZB (λi:o m=>bT r (i.castAdd n))≠ZB (λi:o n=>bT r (i.natAdd m)):=by
    intro S
    exact b (BT _ _ (jS r y) (jO r z) S)
   rw[vq f g w t e c u v j l q a r y z Q,qD,qD]
  ·simp only[bC,aF,kX z,qD,X8,uL]
 ·simp only[bC,aF,kX y,uL,X8]
lemma OL{n p:Z}(r:Zb (o (n+p)))(d:Z):dM (λi=>((jK r d i).val:D))=kN r d:=by
 let x:∀i j,(jK r d i).val=(jK r d j).val↔j8 r d i=j8 r d j:=by
  intro i j;rw[wl]
  cases i using w1 <;> cases j using w1 <;>
   simp[j8,jK,wG,wE] <;>
   rename_i i j <;> cases i using w1 <;> cases j using w1 <;>
   simp[wG,wE,zE,wS,QU.inl.injEq,QU.inr.injEq,fB,fC,wo,wp,zF,Jx,bT,iF,wl]
 ext S;simp[dM,kN,dK,Ĥ,x]
end
end
open Filter MeasureTheory
open scoped Topology ContDiff Classical
open Finset
section
abbrev Zp(J h:Z):=o J× o h
abbrev Qq:=(n:Z)->(o n->O)->O
abbrev Bb(J h:Z):=(N (Zp J h)->Z->O)→ₗ[O] O
variable {J h s n p k X:Z}{δ τ:O}
def ZJ(u:Zp J h):=u.1.val*h+u.2.val
lemma HW:dq (ZJ (J:=J) (h:=h)):=by
 rintro⟨a,x⟩ ⟨b,y⟩ z;change a.val*h+x.val=b.val*h+y.val at z
 have u:a=b:=by
  apply wf;rcases lt_trichotomy a.val b.val with lt | eq | gt
  ·have:=p2 h lt
   rw[p5] at this;omega
  ·exact eq
  ·have:=p2 h gt
   rw[p5] at this;omega
 subst b;exact hV.ext rfl (wf (Nat.add_left_cancel z))
def XN(c:o s->o J)(h:Z)(i:o s):=(c i).val*h
def ZH(c:o s->o J)(v:o s->o h)(i:o s):Zp J h:=(c i,v i)
def Xi(c:o s->o J)(h:Z):=aW (h:=h) (λi=>(XN c h i:D))
lemma V2(c:o s->o J)(v:o s->o h):v∈Xi c h↔dq (ZH c v):=by
 let e:cw (λi=>(XN c h i:D)) v =(λi=>(ZJ (ZH c v i):D)):=by
  ext i;simp[cw,XN,ZH,ZJ]
 simp[Xi,aW,mem_filter,dC,Q5];simp[e,dq,Int.natCast_inj,HW.eq_iff]
lemma UD(δ:O)(c:o s->o J):∀ᶠ X:Z in bg,∀i,XN c (aD δ X) i<=J*aD δ X:=Eventually.of_forall λ_ i=>p2 _ (c i).isLt.le
lemma UJ(c:o s->o J)(b:o J)(x:(o (s+1)->o h)->W):(∑v∈Xi (w3 c b) h,x v)=∑v∈Xi c h,∑u:o h,if ∀i,ZH c v i≠(b,u) then x (w3 v u) else 0:=by
 simp[Xi,aW,sum_filter]
 rw[<-nu (wm (λ_:o (s+1)=>o h)) (λt=>if dq (cw (λi=>(XN (w3 c b) h i:D)) (w3 t.2 t.1)) then x (w3 t.2 t.1) else 0) _ (λ_=>rfl)]
 rw[nw,sum_comm]
 have eq (u:o h) (v:o s->o h):ZH (w3 c b) (w3 v u)=w3 (ZH c v) (b,u):=by
  funext i;cases i using wH <;> simp[ZH]
 have de {d:Z} (a:o d->o J) (v:o d->o h):dq (cw (λi=>(XN a h i:D)) v)↔dq (ZH a v):=by
  simpa[Xi,aW,mem_filter,dC,Q5] using V2 a v
 apply dU rfl;intro v _;by_cases y:dq (ZH c v)
 ·simp[de,eq,wb,y,pw]
 ·simp[de,eq,wb,y]
def Q3(τ:O)(f:(o n->O)->O)(X:Z)(b:o n->Zp J h)(m:Z):=aO X (aE τ f) m (ZJ ∘ b)
def X1(a:o J->O)(b:o n->Zp J h):=∏i,a (b i).1
def Xf(τ:O)(a:o J->O)(X:Z)(f:(o n->O)->O) (S:N (Zp J h))(m:Z):=∑b:o n->Zp J h,aF n (uu b)*X1 a b *(if ∀i,b i∈S then Q3 τ f X b m else 0)
def ZY(τ:O)(a:o J->O)(k X:Z)(f:Qq)(S:N (Zp J h))(m:Z):=∑n:o (k+1),Xf τ a X (f n) S m
def Y8(τ:O)(X:Z)(f:(o n->O)->O)(g:(o p->O)->O) (b:o (n+p)->Zp J h)(S:N (Zp J h))(m:Z):O:=if ∀i,b i∈S then
  Q3 τ f X (b ∘ w5 p) m*Q3 τ g X (b ∘ w4 n) m
 else 0
lemma Tk(τ:O)(a:o J->O)(X:Z)(f:(o n->O)->O) (g:(o p->O)->O)(S:N (Zp J h))(m:Z):Xf τ a X f S m*Xf τ a X g S m=∑b:o (n+p)->Zp J h,bC (aF n) (aF p) (uu b)*X1 a b *Y8 τ X f g b S m:=by
 unfold Xf;rw[sum_mul_sum,<-sum_product'];apply sum_equiv (wg n p)
 ·simp
 rintro⟨b,d⟩ _
 let v:(∀i,w0 b d i∈S)↔(∀i,b i∈S)/\(∀i,d i∈S):=by
  constructor
  ·intro x
   exact⟨λi=>by simpa using x (i.castAdd p),λi=>by simpa using x (i.natAdd n)⟩
  ·rintro⟨y,u⟩ i
   cases i using w1 <;> simp[y,u]
 let z:X1 a (w0 b d)=X1 a b*X1 a d:=by unfold X1;rw[wa];simp
 simp[show(wg n p) (b,d)=w0 b d from rfl,Y8,v,bC,Dz,Bj,z,dr,wG,wE]
 split_ifs <;> first | ring1 | tauto
abbrev ZK{x:Type}[Y x](r:Zb x):=dp (Zq r)
lemma Tc{α:Type}[Y α][QF α](r:Zb (o n))(x:(o n->α)->O):∑b∈eW (y:=α) r,x b=∑u:o (ZK r)->α,if dq u then x (u ∘ iF r) else 0:=by
 let e:{b // b∈eW (y:=α) r}≃(o (ZK r) ↪ α):=(RI r).trans ((ny (Zq r)).embeddingCongr (uj α))
 let d:(o (ZK r) ↪ α)≃{u:o (ZK r)->α // dq u}:=⟨λf=>⟨f,f.injective⟩,λf=>⟨f.1,f.2⟩,λ_=>rfl,λ_=>rfl⟩
 rw[<-sum_filter,<-sum_coe_sort]
 conv_rhs=>rw[<-sum_coe_sort]
 apply nu (e.trans (d.trans (uf (λu=>by simp))))
 intro b;congr 1;funext i;change b.val i=(RI r b) ((ny (Zq r)).symm (iF r i));rw[iF,ui];rfl
lemma Tb(r:Zb (o n))(x:(o n->Zp J h)->O):∑b∈eW (y:=Zp J h) r,x b=∑c:o (ZK r)->o J,∑v∈Xi c h,x (ZH c v ∘ iF r):=by
 rw[Tc]
 conv_rhs=>simp[Xi,aW,sum_filter];rw[<-Y.sum_prod_type']
 let e:(o (ZK r)->Zp J h)≃((o (ZK r)->o J)×(o (ZK r)->o h)):=⟨λu=>(fH ∘ u,fI ∘ u),λt=>ZH t.1 t.2,λ_=>rfl,λ_=>rfl⟩
 apply nu e;intro b
 have y {c:o (ZK r)->o J} (v:o (ZK r)->o h):dq (cw (λi=>(XN c h i:D)) v)↔dq (ZH c v):=by simpa[Xi,aW,mem_filter,dC,Q5] using V2 c v
 simp[y];rfl
end
section
variable {J h s n p k X:Z}{δ τ:O}
def BN(a:o J->O)(r:Zb (o n))(c:o (ZK r)->o J):=∏i,a (c (iF r i))
def Xe(a:o J->O)(δ:O):=δ*∑i,a i^2
lemma NC(a:o J->O)(r:Zb (o (n+p))) (w:ut (w5 p) r = ⊥) (t:ut (w4 n) r = ⊥) (z:pt (λi:o n=>bT r (i.castAdd p)) =pt (λi:o p=>bT r (i.natAdd n))):
 (∑c:o (ZK r)->o J,BN a r c)=(∑i,a i^2)^ZK r:=by
 let u:uq (λi:o n=>iF r (i.castAdd p)):=by
  refine⟨λ_ _ h=>jS r w (jk wn h),?_⟩;intro i;obtain⟨j,rfl⟩:=k4 r i;cases j using w1 with
  | left j=>exact⟨j,rfl⟩
  | right j=>
   obtain⟨x,y⟩:=z.symm ▸ (px (f:=λi:o p=>bT r (i.natAdd n)) j);exact⟨x,wf y⟩
 let v:uq (λi:o p=>iF r (i.natAdd n)):=by
  refine⟨λ_ _ h=>jO r t (jk wn h),?_⟩;intro i;obtain⟨j,rfl⟩:=k4 r i;cases j using w1 with
  | right j=>exact⟨j,rfl⟩
  | left j=>
   obtain⟨x,y⟩:=z ▸ (px (f:=λi:o n=>bT r (i.castAdd p)) j);exact⟨x,wf y⟩
 have e (c:o (ZK r)->o J):BN a r c=∏i,a (c i)^2:=by
  rw[BN,wa,prod_pow,u0];congr 1
  ·exact nx (ug _ u) _ _ (λ_=>rfl)
  ·exact nx (ug _ v) _ _ (λ_=>rfl)
 simp[e];rw[<-Y.prod_sum (λ(_:o (ZK r)) (b:o J)=>a b^2),prod_const,card_univ,nt]
def YL(τ:O)(X:Z)(L:Bb J h) (f:(o n->O)->O)(g:(o p->O)->O) (r:Zb (o (n+p)))(c:o (ZK r)->o J):O:=∑v∈Xi c h,L (Y8 τ X f g (ZH c v ∘ iF r))
lemma NH(a:o J->O)(τ:O)(X:Z)(L:Bb J h) (f:(o n->O)->O)(g:(o p->O)->O):L (λS m=>Xf τ a X f S m*Xf τ a X g S m)=∑r:Zb (o (n+p)),bC (aF n) (aF p) r*∑c:o (ZK r)->o J,BN a r c*YL τ X L f g r c:=by
 let K:=bC (aF n) (aF p)
 let y:(λS m=>Xf τ a X f S m*Xf τ a X g S m)=∑b:o (n+p)->Zp J h,(K (uu b)*X1 a b) • Y8 τ X f g b:=by
  ext S m;simp[Tk,dR,Pi.smul_apply,u2,K]
 rw[y,FE,<-N.sum_fiberwise_of_maps_to (g:=λb:o (n+p)->Zp J h=>uu b) (t:=univ) (λ_ _=>dC _)]
 apply dU rfl;intro r _;simp[WY,u2]
 calc
  _=∑b∈eW (y:=Zp J h) r,K r*X1 a b*L (Y8 τ X f g b):=by refine dU (by ext;simp[eW]) ?_;intro b x;rw[(nL r b).mp x]
  _=_:=by rw[Tb];simp[YL,dE,ks];rfl
def DS(δ τ:O)(J:Z)(L:(X:Z)->Bb J (aD δ X))(κ:O)(f:Qq):Prop:=∀n p:Z,∃Vxa:Zb (o (n+p))->W,(∀(r:Zb (o (n+p))) (c:o (ZK r)->o J),bf (λX=>(YL τ X (L X) (f n) (f p) r c:W))
     bg (𝓝 ((δ:W)^ZK r*Vxa r)))/\(∀r,ut (w5 p) r = ⊥->ut (w4 n) r = ⊥->pt (λi:o n=>bT r (i.castAdd p))≠pt (λi:o p=>bT r (i.natAdd n))->Vxa r=0)/\
   ∀l:O,(∑r,(bC (aF n) (aF p) r:W)*((l:W)^ZK r*Vxa r)) =if n=p then ((κ*(Yy l n*fG (f n)):O):W) else (0:W)
lemma DS.eval{L:(X:Z)->Bb J (aD δ X)}{κ:O}{f:Qq}(h:DS δ τ J L κ f) (a:o J->O)(k:Z):bf (λX=>L X (λS m=>ZY τ a k X f S m^2)) bg
  (𝓝 (κ*lZ (Xe a δ) k f)):=by
 let l:=Xe a δ
 have g (n p:Z):bf (λX=>L X (λS m=>Xf τ a X (f n) S m*Xf τ a X (f p) S m))
   bg (𝓝 (if n=p then κ*(Yy l n*fG (f n)) else 0)):=by
  obtain⟨u,d,t,e⟩:=h n p
  have y (r:Zb (o (n+p))):bf (λX=>(bC (aF n) (aF p) r:W)*∑c:o (ZK r)->o J,(BN a r c:W)*(YL τ X (L X) (f n) (f p) r c:W))
    bg (𝓝 ((bC (aF n) (aF p) r:W)*((l:W)^ZK r*u r))):=by
   have x:=(Ev univ λc _=>(d r c).const_mul (BN a r c:W)).const_mul (bC (aF n) (aF p) r:W)
   rw[<-sum_mul,<-bb] at x;by_cases v:ut (w5 p) r = ⊥
   ·by_cases y:ut (w4 n) r = ⊥
    ·by_cases z:pt (λi:o n=>bT r (i.castAdd p)) =pt (λi:o p=>bT r (i.natAdd n))
     ·rw[NC a r v y z] at x
      convert x using 2;simp only[l,Xe,bQ,bW,q3];ring
     ·simpa[t r v y z] using x
    ·simp[bC,aF,y]
   ·simp[bC,aF,v]
  have w:=Ev univ λr _=>y r;rw[e l] at w
  simpa only[NH,bX,UB bc,ni,dr,<-bQ,<-bb] using Complex.continuous_re.continuousAt.tendsto.comp w
 have x:=Ev univ λi (_:i∈@univ (o (k+1)) _)=>Ev univ λj (_:j∈@univ (o (k+1)) _)=>g i.val j.val
 simp only[wl,sum_ite_eq,dC,↓reduceIte,<-dE] at x;rw[w2 (λn=>Yy l n*fG (f n)) (k+1)] at x;apply x.congr'
 filter_upwards with X
 have z:(λS m=>ZY (h:=aD δ X) τ a k X f S m^2)=∑i:o (k+1),∑j:o (k+1),λS m=>Xf τ a X (f i) S m*Xf τ a X (f j) S m:=by
  ext S m;simp only[ZY,u0,sum_mul_sum,dR]
 rw[z,FE];simp only[FE]
end
section
variable {J h s n p k X:Z}{δ τ σ:O}
def xp(X m:Z)(z:Zp J h):=Zg (m+ZJ z)/nn X
def Kw(J h X:Z):Bb J h where
 toFun Vxb:=Zk X (Vxb univ)
 map_add' _ _:=T9 _ _ _
 map_smul' _ _:=kJ _ _ _
def FF(b:o J)(h X:Z):Bb J h where
 toFun Vxb:=∑u:o h,Zk X (λm=>Vxb (univ.erase (b,u)) m*xp X m (b,u))
 map_add' F z:=by simp[Pi.add_apply,add_mul,T9,dP]
 map_smul' r F:=by simp[Pi.smul_apply,u2,ks,kJ,dE,RingHom.id_apply]
def Bf(σ:O)(w:(o 1->O)->O)(X m:Z)(z:Zp J h):=aO X (aE σ w) m (λ_=>ZJ z)
def Fk(σ:O)(w:(o 1->O)->O)(b:o J)(h X:Z):Bb J h where
 toFun Vxb:=∑u:o h,∑v:o h,if u≠v then
  Zk X (λm=>Vxb ((univ.erase (b,u)).erase (b,v)) m *Bf σ w X m (b,u)^2*xp X m (b,v)) else 0
 map_add' F e:=by
  have eq (z:Prop) [Decidable z] (x y:O):(if z then x+y else 0)=(if z then x else 0)+(if z then y else 0):=by split <;> simp
  simp[Pi.add_apply,add_mul,T9,eq,dP]
 map_smul' r F:=by simp[Pi.smul_apply,u2,ks,kJ,dE,RingHom.id_apply,mul_ite,qD]
def Ky(i:o n->o s)(τ:O)(F:(o n->O)->O) (x:Zc F)(y:G O ∞ F):=dD (bU (aR (o n)) (λv=>(aE τ F (fQ v):W)) (g6 _ (f7 _ _ x)) (iQ _ (gN _ _ x y))) (dM (λj=>((i j).val:D)))
lemma HV(z:0 < δ)(c:o s->o J) (i:o n->o s)(j:un i)(r:0<n) (F:(o n->O)->O)(x:Zc F)(y:G O ∞ F) (t:uI F⊆aP n τ)(e:0<=τ)(w:τ<1):bf (λX=>∑v∈Xi c (aD δ X),(Zk X (Q3 τ F X (ZH c v ∘ i)):W))
  bg (𝓝 ((δ:W)^s*Ky i τ F x y)):=by
 cases n with
 | zero=>omega
 | succ n=>
  obtain⟨M,u⟩:=(gN τ F x y).continuous.bounded_above_of_compact_support (f7 τ F x)
  exact tJ z i j (λX=>XN c (aD δ X)) (UD δ c) (aE τ F) τ e w (jA τ _ t) (g6 _ (f7 _ _ x)) (iQ _ (gN _ _ x y)) M ((qa _).trans (u 0)) (λv _=>by simpa using u v)
lemma V0(bv:dQ)(z:0 < δ)(c:o s->o J)(b:o J) (i:o n->o s)(g:un i) (F:(o n->O)->O)(x:Zc F)(y:G O ∞ F) (q:uI F⊆aP n τ)(a:0<=τ)(d:τ<1/2):bf (λX=>∑v∈Xi c (aD δ X),∑u:o (aD δ X),
  if ∀j,ZH c v j≠(b,u) then
   (Zk X (λm=>Q3 τ F X (ZH c v ∘ i) m*xp X m (b,u)):W) else 0)
  bg (𝓝 ((δ:W)^(s+1)*Ky i τ F x y)):=by
 obtain⟨M,w⟩:=(gN τ F x y).continuous.bounded_above_of_compact_support (f7 τ F x)
 let r:=wN bv z i g (λX=>XN (w3 c b) (aD δ X)) (UD δ (w3 c b)) (aE τ F) τ a d (jA τ _ q) (g6 _ (f7 _ _ x)) (iQ _ (gN _ _ x y)) M ((qa _).trans (w 0)) (λv _=>by simpa using w v)
 apply r.congr'
 filter_upwards with X
 unfold Xi
 let e:=UJ c b (h:=aD δ X) (λt=>(Zk X (λm=>aO X (aE τ F) m (cW i (λj=>XN (w3 c b) (aD δ X) j.castSucc) (λj=>t j.castSucc)) *Zg (m+(XN (w3 c b) (aD δ X) (wF s)+(t (wF s)).val))):W) /
   (nn X:W))
 unfold Xi at e;rw[e];apply dU rfl;intro v _;apply dU rfl;intro u _;split
 ·simp[Q3,dr,xp,Zk,<-ku,<-sum_div,XN,wK,wR,ZJ,ZH,bO]
  unfold cW;ring
 ·rfl
lemma HS(x:0 < δ)(a:0<=τ)(d:τ+τ<1) (f:(o n->O)->O)(g:(o p->O)->O) (j:Zc f)(e:Zc g) (u:G O ∞ f)(w:G O ∞ g) (z:uI f⊆aP n τ)(y:uI g⊆aP p τ) (q:0<n+p) (r:Zb (o (n+p)))(c:o (ZK r)->o J):
 bf (λX=>(YL τ X (Kw J (aD δ X) X) f g r c:W))
  bg (𝓝 ((δ:W)^ZK r*dW (τ+τ) (aY f g) (bF f g j e) (bZ f g u w) r)):=by
 apply(HV x c (iF r) (k4 r) q (aY f g) (bF f g j e) (bZ f g u w) (d9 f g z y) (by positivity) d).congr'
 filter_upwards[bh 2] with X b
 rw[YL,bb];apply dU rfl
 intro v _;let t:=ZH c v ∘ iF r;let eq:ZJ ∘ t=w0 (ZJ ∘ t ∘ w5 p) (ZJ ∘ t ∘ w4 n):=by funext i;cases i using w1 <;> simp
 change(Zk X (Q3 (τ+τ) (aY f g) X t):W)=(Zk X (Y8 τ X f g t univ):W)
 congr 2;funext m;simp[Q3,Y8,eq,k8 f g z y b,dC,implies_true,↓reduceIte]
lemma Jl{x:Type}(i:o n->o s)(y:un i) (v:o s->x)(a:x):(∀j,(v ∘ i) j≠a)↔∀j,v j≠a:=by
 constructor
 ·intro H j;obtain⟨k,rfl⟩:=y j;exact H k
 ·exact λH j=>H _
lemma HR(bv:dQ)(y:0 < δ)(Q:0<=τ)(a:τ+τ<1/2) (b:o J)(f:(o n->O)->O)(g:(o p->O)->O) (d:Zc f)(q:Zc g) (j:G O ∞ f)(e:G O ∞ g) (w:uI f⊆aP n τ)(z:uI g⊆aP p τ) (r:Zb (o (n+p)))(c:o (ZK r)->o J):
 bf (λX=>(YL τ X (FF b (aD δ X) X) f g r c:W))
  bg (𝓝 ((δ:W)^ZK r*((δ:W)*dW (τ+τ) (aY f g) (bF f g d q) (bZ f g j e) r))):=by
 rw[<-ks,<-qy]
 apply(V0 bv y c b (iF r) (k4 r) (aY f g) (bF f g d q) (bZ f g j e) (d9 f g w z) (by positivity) a).congr'
 filter_upwards[bh 2] with X l
 simp only[YL,FF,Jf.coe_mk,AddHom.coe_mk,bb];apply dU rfl;intro v _;apply dU rfl
 intro u _;let t:=ZH c v ∘ iF r;have eq:ZJ ∘ t=w0 (ZJ ∘ t ∘ w5 p) (ZJ ∘ t ∘ w4 n):=by funext i;cases i using w1 <;> simp
 have x:(∀i,t i∈univ.erase (b,u))↔∀i,ZH c v i≠(b,u):=by simp only[mem_erase,dC,and_true,t,Jl _ (k4 r)]
 by_cases H:∀i,ZH c v i≠(b,u)
 ·rw[kY H]
  congr 2;funext m;unfold Y8;rw[kY (x.mpr H)];change Q3 _ _ _ t _*_=Q3 _ _ _ (t ∘ _) _*Q3 _ _ _ (t ∘ _) _*_;unfold Q3;rw[eq,k8 f g w z l]
 ·dsimp only[t] at x
  simp only[kX H,Y8,kX (mt x.mp H),uL,Zk,sum_const_zero,KB,nR]
lemma HQ(bv:dQ)(R:0 < δ)(ht:0<=τ)(hs:0<=σ)(Qn:2*(τ+σ)<1/2) (b:o J)(f:(o n->O)->O)(g:(o p->O)->O) (w:(o 1->O)->O) (E:Zc f)(K:Zc g)(T:Zc w) (A:G O ∞ f)(F:G O ∞ g)(B:G O ∞ w)
 (l:uI f⊆aP n τ)(a:uI g⊆aP p τ)(x:uI w⊆aP 1 σ)(r:Zb (o (n+p)))(c:o (ZK r)->o J):bf (λX=>(YL τ X (Fk σ w b (aD δ X) X) f g r c:W))
  bg (𝓝 ((δ:W)^ZK r*((δ:W)^2*jQ τ σ f g w E K T A F B r))):=by
 have H:=V0 bv R (w3 c b) b (jK r 1) (KD r 1) (k5 f g w) (jB f g w E K T) (m9 f g w A F B) (d9 _ _ (d9 f w l x) (d9 g w a x)) (by positivity) (by linarith)
 unfold Ky at H;rw[OL] at H;rw[<-ks,<-Em];apply H.congr'
 filter_upwards[bh 2] with X Q
 rw[UJ];simp only[YL,Fk,Jf.coe_mk,AddHom.coe_mk,bb]
 apply dU rfl;intro v _;apply dU rfl;intro u _;let t:=ZH c v ∘ iF r;have he:=Jl (iF r) (k4 r) (ZH c v) (b,u)
 have ec:ZH (w3 c b) (w3 v u)=w3 (ZH c v) (b,u):=by funext i;cases i using wH <;> simp[ZH]
 have eq:ZJ ∘ (ZH (w3 c b) (w3 v u) ∘ jK r 1) =w0 (w0 (ZJ ∘ t ∘ w5 p) (λ_:o 1=>ZJ (b,u)))
   (w0 (ZJ ∘ t ∘ w4 n) (λ_:o 1=>ZJ (b,u))):=by
  rw[ec];have M (j:o (ZK r)):w5 1 j=j.castSucc:=rfl;have U (j:o 1):w4 (ZK r) j=wF (ZK r):=by fin_cases j;rfl
  funext i
  cases i using w1 <;> rename_i i <;> cases i using w1 <;>
   simp only[uo,jK,wG,wE,t,M,U,wK,wR]
 rw[ite_sum_zero];apply dU rfl;intro y _
 have ey:(∀j,ZH (w3 c b) (w3 v u) j≠(b,y))↔(∀j,ZH c v j≠(b,y))/\u≠y:=by
  rw[ec,o.forall_fin_succ'];simp[and_comm]
 have d:(∀i,t i∈(univ.erase (b,u)).erase (b,y))↔(∀i,ZH c v i≠(b,y))/\(∀i,ZH c v i≠(b,u)):=by
  simp only[mem_erase,dC,and_true,forall_and,t,Jl _ (k4 r)]
 simp only[ey];dsimp only[t] at d;by_cases S:u≠y
 ·rw[kY S]
  by_cases q:∀i,ZH c v i≠(b,u)
  ·rw[kY q]
   by_cases z:∀i,ZH c v i≠(b,y)
   ·rw[kY ⟨z,S⟩]
    congr 2;funext m;unfold Y8;rw[kY (d.mpr ⟨z,q⟩)];simp only[Q3,eq,k5,k8 _ _ (d9 f w l x) (d9 g w a x) Q,k8 f w l x Q,k8 g w a x Q,Bf,t]
    ring
   ·simp only[z,false_and,↓reduceIte,Y8,kX (mt d.mp (λe=>z e.1)),uL,Zk,sum_const_zero,KB,nR]
  ·simp only[kX q,Y8,kX (mt d.mp (λe=>q e.2)),uL,Zk,sum_const_zero,KB,nR]
 ·simp[S]
end
section
variable {J h s n p k X:Z}{δ τ σ:O}{f:Qq}
lemma T1(J:Z)(e:0 < δ)(Q:0<=τ)(b:τ+τ<1) (t:dN τ k f)(d:f 0=0):DS δ τ J (λX=>Kw J (aD δ X) X) 1 f:=by
 intro n p;by_cases a:0<n+p
 ·obtain⟨z,x,y,g⟩:=t.all_properties n
  obtain⟨j,w,u,_⟩:=t.all_properties p;refine⟨_,HS e Q b (f n) (f p) x w z j y u a,vk (f n) (f p) x w z j y u,?_⟩
  intro l;by_cases h:n=p
  ·subst p
   simpa[ZK] using qW l (f n) x z y g
  ·simpa[h,ZK] using rO h l (f n) (f p) x w z j y u
 ·obtain rfl:n=0:=by omega
  obtain rfl:p=0:=by omega
  refine⟨λ_=>0,?_,by simp,?_⟩
  ·intro r c
   have q (v:o 0->O):aE τ (f 0) v=0:=by rw[fF τ (f 0) (t.all_properties 0).2.2.1 v (λi=>o.elim0 i),d];simp
   simp[YL,Kw,Y8,Q3,Et,q,Zk]
  ·simp[d]
lemma T0(bv:dQ)(j:0 < δ)(i:0<=τ)(d:τ+τ<1/2) (b:o J)(t:dN τ k f):DS δ τ J (λX=>FF b (aD δ X) X) δ f:=by
 intro n p;obtain⟨z,x,y,c⟩:=t.all_properties n;obtain⟨w,v,u,_⟩:=t.all_properties p;refine⟨_,HR bv j i d b (f n) (f p) x v z w y u,?_,?_⟩
 ·intro r q a g
  rw[vk _ _ x v z w y u r q a g,qD]
 intro l;simp[ky _ (δ:W) _,<-dE];by_cases e:n=p
 ·subst p
  rw[qW l (f n) x z y c];simp
 ·rw[rO e l (f n) (f p) x v z w y u]
  simp[e]
lemma HZ(bv:dQ)(g:0 < δ)(H:0<=τ)(A:0<=σ)(i:2*(τ+σ)<1/2) (b:o J)(q:dN τ k f)(w:(o 1->O)->O) (j:Zc w)(v:G O ∞ w)(z:uI w⊆aP 1 σ):DS δ τ J (λX=>Fk σ w b (aD δ X) X) (δ^2*fG w) f:=by
 intro n p;obtain⟨u,x,y,a⟩:=q.all_properties n;obtain⟨d,c,t,_⟩:=q.all_properties p;refine⟨_,HQ bv g H A i b (f n) (f p) w x c j u d v y t z,?_,?_⟩
 ·intro r S R Q
  rw[vq _ _ _ x c j u d v y t z r S R Q,qD]
 intro l;simp[ky _ ((δ:W)^2) _,<-dE];by_cases e:n=p
 ·subst p
  rw[LW l (f n) x u y a w j v z];simp;ring
 ·rw[MY e l (f n) (f p) x c u d y t w j v z]
  simp[e]
end
section
variable {J h s n p k X:Z}{δ τ σ:O}{f:Qq}{m:Z}
open ZMod renaming chineseRemainder->DC,val_natCast->Č
def Yk{x:Type}{n:Z}(S:{S:N x // S.card=n}):o n ↪ x:=
 ((nv (show dp S.val=n by simp[S.property])).symm.toEmbedding).trans (Function.Embedding.subtype _)
lemma Fy{z:Type}[QF z]{n:Z}(S:{S:N z // S.card=n}):univ.image (Yk S)=S.val:=by
 let e:=(nv (show dp S.val=n by simp[S.property])).symm;ext x;simp[d1,dC,Q5];constructor
 ·rintro⟨i,rfl⟩;exact(e i).2
 ·intro y;exact⟨e.symm ⟨x,y⟩,jk QH.val (e.apply_symm_apply ⟨x,y⟩)⟩
def kC{x:Type}[QF x]{n:Z} (t:{S:N x // S.card=n}× ue (o n)):{b:o n->x // dq b}:= ⟨Yk t.1 ∘ t.2,(Yk t.1).injective.comp t.2.injective⟩
lemma pU{z:Type}[QF z]{n:Z} (t:{S:N z // S.card=n}× ue (o n)):univ.image (kC t).val=t.1.1:=by
 rw[<-Fy t.1];ext x;simp[d1,dC,Q5,kC,uo];constructor
 ·rintro⟨i,y⟩
  exact⟨t.2 i,y⟩
 ·rintro⟨i,y⟩
  exact⟨t.2.symm i,by simpa using y⟩
lemma xZ(α:Type)[QF α](n:Z):uq (kC (x:=α) (n:=n)):=by
 constructor
 ·rintro⟨S,e⟩ ⟨T,d⟩ y
  have u:S=T:=by apply po;rw[<-pU (S,e),<-pU (T,d),y]
  subst T;have v:e=d:=by apply hC.ext;intro i;apply(Yk S).injective;exact jl (jk QH.val y) i
  subst d;rfl
 ·intro b
  let S:{S:N α // S.card=n}:=⟨univ.image b.val,by rw[card_image_of_injective _ b.2];simp⟩
  have y:pt (Yk S)=pt b.val:=by ext x;have z:=N.ext_iff.mp (Fy S) x;simpa only[d1,dC,Q5,S,pw] using z
  obtain⟨e,y⟩:=oQ (Yk S) b.val b.2 y;exact⟨(S,e),po y.symm⟩
def Ye(τ:O)(a:o J->O)(f:Qq)(X m:Z)(S:N (Zp J h)):O:=(∏z∈S,a z.1)*Q3 τ (f S.card) X (Yk ⟨S,rfl⟩) m
set_option maxHeartbeats 800000 in
lemma Fc(a:o J->O)(t:dN τ k f)(j:2<=X) (S:N (Zp J h))(d:S.card=n)(b:o n->Zp J h) (x:dq b)(y:univ.image b=S):Ye τ a f X m S=X1 a b*Q3 τ (f n) X b m:=by
 subst n
 let c:pt (Yk ⟨S,rfl⟩)=pt b:=by ext z;let r:=N.ext_iff.mp ((Fy ⟨S,rfl⟩).trans y.symm) z;simpa[d1,dC,Q5,pw] using r
 obtain⟨e,w⟩:=oQ (Yk ⟨S,rfl⟩) b x c
 let v:X1 a b=∏z∈S,a z.1:=by simpa[y,X1] using(prod_image (s:=univ) (f:=λz:Zp J h=>a z.1) x.injOn).symm
 rw[v,w];unfold Ye Q3
 apply jk ((∏z∈S,a z.1) * ·);let u:=t.all_properties S.card;exact(qz j (aE τ (f S.card)) (mJ _ u.2.2.1 u.2.2.2) e (ZJ ∘ Yk ⟨S,rfl⟩)).symm
lemma Ti(a:o J->O)(w:dN τ k f)(u:2<=X) (B:N (Zp J h))(n:Z):Xf τ a X (f n) B m=∑S∈powersetCard n B,Ye τ a f X m S:=by
 let A:=Zp J h;let x:=λb:o n->Zp J h=>X1 a b*(if ∀i,b i∈B then Q3 τ (f n) X b m else 0)
 have y:Xf τ a X (f n) B m=∑b:{b:o n->Zp J h // dq b},((fL n):O)⁻¹*x b.val:=by
  unfold Xf;simp only[aF,Zb.ker_eq_bot_iff,WP,uL,ks];rw[<-sum_filter]
  exact sum_subtype (p:=λb:o n->Zp J h=>dq b) (univ.filter λb=>dq b) (by simp) _
 rw[y,<-nu (ug kC (xZ (Zp J h) n)) (λt=>((fL n):O)⁻¹*x (kC t).val) _ (λ_=>rfl),nw]
 have v (S:{S:N (Zp J h) // S.card=n}) (e:ue (o n)):x (kC (S,e)).val=if S.val⊆B then Ye τ a f X m S.val else 0:=by
  have z:(∀i,(kC (S,e)).val i∈B)↔S.val⊆B:=by rw[<-pU (S,e)];simp[N.subset_iff]
  dsimp only[x];simp only[z,Fc a w u _ S.property _ (kC (S,e)).property (pU (S,e)),mul_ite,qD]
 simp only[v,sum_const,card_univ,Y.card_perm,nt,qj];have j:((fL n):O)≠0:=by positivity
 simp only[<-ks,V3 j,qn]
 rw[<-sum_subtype (p:=λS:N (Zp J h)=>S.card=n) (powersetCard n univ) (by intro S;simp) (λS=>if S⊆B then Ye τ a f X m S else 0),<-sum_filter]
 apply dU _ (λ_ _=>rfl);ext S;simp[and_comm]
end
section
variable {J h s n p k X m:Z}{τ:O}{f:Qq}
def ZN(d:O)(f:Qq):Qq:=λj t=>f j t+d*f8 (f (j+1)) t
lemma An(d:O)(y:dN τ k f):dN τ k (ZN d f):=by
 refine⟨y.1,?_,?_⟩
 ·intro j _
  obtain⟨r,w,c,u⟩:=y.all_properties j;obtain⟨b,z,q,a⟩:=y.all_properties (j+1);refine⟨r.add (jm.mul (yA _ z b)),w.add ((wQ _ z).mul_left),?_,?_⟩
  ·exact(Tr (f j) (λt=>d*f8 (f (j+1)) t)).trans
    (py c ((Vo (g:=λx:O=>d*x) (by simp) _).trans (lN _ z q)))
  ·intro e v
   simp[ZN,u e v,Ju _ a e v]
 ·intro j l
  ext t;simp[ZN,y.2.2 j l,y.2.2 (j+1) (by omega)]
lemma Kx(d:O)(w:dN τ k f)(q:τ<1)(t:2<=X) (z:Zp J h)(g:(m+ZJ z).Prime)(c:X< m)(b:o n->Zp J h):Q3 τ (ZN d f n) X b m =Q3 τ (f n) X b m+d*Q3 τ (f (n+1)) X (w3 b z) m:=by
 let y:=w.all_properties (n+1)
 let j:=w.all_properties n;let e:ZJ ∘ w3 b z=w3 (ZJ ∘ b) (ZJ z):=by funext i;cases i using wH <;> simp
 unfold Q3;rw[e,xQ t (c.trans_le (p6 _ _)) g _ q (jA τ _ y.2.2.1)];let x:=λv:o n->O=>aE τ (f n) v+d*aE τ (f (n+1)) (w3 v 0)
 let r:∀v:o n->O,(∀i,0<=v i)->aE τ (ZN d f n) v=x v:=by
  intro v u;dsimp[x]
  rw[Ec _ y.2.1 y.1 y.2.2.1 v u,fF τ _ ((An d w).all_properties n).2.2.1 _ u,fF τ _ j.2.2.1 _ u,fF τ _ (lN _ y.2.1 y.2.2.1) _ u]
  unfold ZN
  rw[integral_add (j.1.continuous.integrable_of_hasCompactSupport j.2.1).integrableOn (((yA _ y.2.1 y.1).continuous.integrable_of_hasCompactSupport (wQ _ y.2.1)).const_mul d).integrableOn,dv]
 rw[mD t m _ _ x r];unfold aO;rw[dE,<-dP];apply dU rfl;intro v _;unfold aV x;ring
lemma DT(a:o J->O)(y:dN τ k f)(z:2<=X) (B:N (Zp J h)):ZY τ a k X f B m=∑S∈B.powerset,Ye τ a f X m S:=by
 unfold ZY;simp_rw[Ti a y z];rw[w2 (λn=>∑S∈powersetCard n B,Ye τ a f X m S) (k+1)]
 have b (S:N (Zp J h)) (x:k<S.card):Ye τ a f X m S=0:=by
  have e (v:o S.card->O) (c:∀i,0<=v i):aE τ (f S.card) v=0:=by rw[fF τ _ (y.all_properties S.card).2.2.1 v c,y.2.2 _ x];simp
  unfold Ye Q3 aO;rw[sum_eq_zero]
  ·simp
  intro d w;unfold aV;rw[e _ (kP z (λi=>Nat.pos_of_mem_divisors (Y.mem_piFinset.mp w i))),qD]
 have eq:∑S∈B.powerset,Ye τ a f X m S=∑S∈B.powerset.filter (λS=>S.card∈range (k+1)),Ye τ a f X m S:=by
  symm;exact sum_subset (filter_subset _ _) λS u x=>b S (by simp[u] at x;omega)
 rw[eq,<-sum_fiberwise_of_maps_to (g:=N.card) (t:=range (k+1)) (λS x=>(mem_filter.mp x).2)]
 apply dU rfl;intro j r
 apply dU _ (λ_ _=>rfl);ext S;simp only[mem_powersetCard,mem_filter,mem_powerset];exact⟨λh=>⟨⟨h.1,h.2.symm ▸ r⟩,h.2⟩,λh=>⟨h.1.1,h.2⟩⟩
lemma Jn(a:o J->O)(u:dN τ k f)(q:τ<1)(y:2<=X) (z:Zp J h)(g:(m+ZJ z).Prime)(d:X< m) (B:N (Zp J h))(l:z∈B):ZY τ a k X f B m=ZY τ a k X (ZN (a z.1) f) (B.erase z) m:=by
 rw[DT a u y,DT a (An _ u) y]
 conv_lhs=>rw[<-insert_erase l,sum_powerset_insert (notMem_erase _ _),<-dP]
 apply dU rfl;intro S e;let j:z∉S:=λh=>notMem_erase z B ((mem_powerset.mp e) h)
 let b:=(Yk (n:=S.card) ⟨S,rfl⟩:o S.card->Zp J h);let w:dq b:=(Yk ⟨S,rfl⟩).injective;let v:univ.image b=S:=Fy ⟨S,rfl⟩
 let r:dq (w3 b z):=o.snoc_injective_iff.mpr ⟨w,by
  rintro⟨i,rfl⟩;exact j (v ▸ mem_image_of_mem _ (dC i))⟩
 let t:univ.image (w3 b z)=Y6 z S:=by refine Eq.trans ?_ (jk (Y6 z) v);ext x;simp[d1,dC,Q5,mem_insert,<-pw,o.range_snoc,hW.mem_insert_iff]
 rw[Fc a u y _ rfl b w v,Fc a u y _ (card_insert_of_notMem j) _ r t,Fc a (An _ u) y _ rfl b w v,Kx _ u q y z g d b]
 let c:X1 a (w3 b z)=X1 a b*a z.1:=by rw[X1,wU];simp[X1]
 rw[c];ring
lemma Ns(a:o J->O)(u:dN τ k f)(j:τ<1)(y:2<=X) (z:Zp J h)(w:(m+ZJ z).Prime)(v:X< m) (B:N (Zp J h))(x:O):ZY τ a k X (ZN (1-x) f) B m =x*ZY τ a k X f B m+(1-x)*ZY τ a k X (ZN 1 f) B m:=by
 rw[DT a (An _ u) y,DT a u y,DT a (An _ u) y,dE,dE,<-dP]
 apply dU rfl;intro S t;unfold Ye;rw[Kx _ u j y z w v,Kx _ u j y z w v];ring
end
section
set_option maxHeartbeats 800000 in
lemma T4:∃w:(o 1->O)->O,Zc w/\G O ∞ w/\uI w⊆aP 1 0.24/\aE 0.24 w 0=1/\fG w<=5:=by
 let b:ContDiffBump (0.12:O):=⟨0.1,0.11,by norm_num,by norm_num⟩;let F:=λv:o 1->O=>b (v 0);have l:G O ∞ F:=b.contDiff.comp (Jp O O (0:o 1))
 have r:uI F⊆pv (λ_=>(0.01:O)) (λ_=>0.23):=by
  apply jj _ isClosed_Icc;intro v y;have t:|v 0-0.12| < 0.11:=by by_contra! H;exact y (b.zero_of_le_dist (by rw[nm];exact H))
  rw[abs_lt] at t;constructor <;> intro i <;> fin_cases i <;> dsimp <;> linarith
 have a:Zc F:=ke.of_isClosed_subset (Hw _) r
 have B:uI F⊆aP 1 0.24:=by
  intro v y;obtain⟨d,c⟩:=r y
  simp only[aP,hW.mem_ofPred_eq,qB,o.sum_univ_one];exact⟨λi=>km (by norm_num:(0:O)<0.01) (d i),lt_of_le_of_lt (c 0) (by norm_num:(0.23:O)<0.24)⟩
 let A:=∫v,F v
 have K:1/5<=A:=by
  let s:=pv (λ_:o 1=>(0.02:O)) (λ_=>0.22)
  have R:∀v∈s,F v=1:=by
   intro v y;apply b.one_of_mem_closedBall;rw[uX,nm,hm]
   have d:0.02<=v 0:=y.1 0;have c:v 0<=0.22:=y.2 0;change _/\_<=(0.1:O);constructor <;> norm_num[b] <;> linarith
  calc
   1/5=∫_:o 1->O in s,(1:O):=by rw[setIntegral_const,u2,Measure.real,O.volume_Icc_pi_toReal (by intro i;norm_num)];norm_num[o.prod_univ_one]
   _=∫v in s,F v:=dx measurableSet_Icc (λv y=>(R v y).symm)
   _<=A:=z0 (l.continuous.integrable_of_hasCompactSupport a) (Eventually.of_forall (λv=>b.nonneg' (v 0)))
 have j:0<A:=by linarith
 let w:=λv=>F v/A
 have e:Zc w:=a.comp_left (g:=λx:O=>x/A) (by simp);have u:G O ∞ w:=l.div_const A;have z:uI w⊆aP 1 0.24:=(Vo (g:=λx:O=>x/A) (by simp) F).trans B
 have q:(∫v,w v)=1:=by unfold w;rw[integral_div];exact div_self j.ne'
 refine⟨w,e,u,z,?_,?_⟩
 ·rw[fF _ _ z 0 (λ_=>kk),zZ,q]
  intro v y;by_contra S;exact y (λi=>((z (YO w S)).1 i).le)
 ·have Q:Zc (λv=>w v^2):=e.comp_left (g:=λx:O=>x^2) (by norm_num)
  calc
   fG w<=∫v,5*w v:=by
    apply integral_mono ((u.continuous.pow 2).integrable_of_hasCompactSupport Q) ((u.continuous.integrable_of_hasCompactSupport e).const_mul 5)
    intro v
    have t:0<=w v:=k2 b.nonneg j.le;have E:w v<=5:=(jx j).mpr ((show F v<=1 from b.le_one).trans (by linarith));change w v^2<=5*w v;rw[u0];exact kx E t
   _=5:=by rw[dv,q,q0]
end
section
open Finset
noncomputable section
section
def Aj(B M x E y:O):=1/800*(M+B^2*x-(1-B)^2*E)-3/2*(B/800)^2*(x+y)
lemma HT{h:Z}(B Vxb:O)(x y z v:o h->O)(u:o h->o h->O) (t:∀i,0<=x i)(a:∀i,x i<=3/2) (r:∀i,x i≠0->z i=Vxb/\Vxb=B*y i+(1-B)*v i) (q:∀i j,i≠j->y i^2*x i*x j<=3/2*u i j):
 Aj B (∑i,z i^2*x i) (∑i,y i^2*x i) (∑i,v i^2*x i)
  (∑i,∑j,if i≠j then u i j else 0)<=Vxb^2:=by
 let c:(∑i,z i^2*x i)+B^2*(∑i,y i^2*x i) -(1-B)^2*(∑i,v i^2*x i)=2*B*Vxb*(∑i,y i*x i):=by
  rw[dE,dE,dE,<-dP,<-dk];apply dU rfl;intro i _;by_cases e:x i=0
  ·simp[e]
  obtain⟨Q,l⟩:=r i e;rw[Q,l];ring
 let d:(∑i,y i*x i)^2<=∑i,∑j,y i^2*x i*x j:=by
  let h:∑i,∑j,(y i*x i*(y j*x j)+y i*x i*(y j*x j))<= ∑i,∑j,(y i^2*x i*x j+y j^2*x j*x i):=by
   apply df;intro i _;apply df;intro j _;nlinarith only[kz (u3 (y i-y j)) (kz (t i) (t j))]
  simp[dP] at h;rw[sum_comm (f:=λi j=>y j^2*x j*x i)] at h;rw[sq,sum_mul_sum];linarith only[h]
 let g:(∑i,y i*x i)^2<=3/2*((∑i,y i^2*x i)+∑i,∑j,if i≠j then u i j else 0):=by
  apply d.trans;rw[<-dP,dE];apply df;intro i _;let b:y i^2*x i=∑j:o h,if i=j then y i^2*x i else 0:=by simp
  conv_rhs=>rhs;lhs;rw[b]
  rw[<-dP,dE];apply df;intro j _;by_cases w:i=j
  ·subst j
   simp[ne_eq,not_true_eq_false,ite_false,kf,ji];rw[kt (3/2:O)];exact kw (a i) (kz (u3 _) (t _))
  ·simpa[w] using q i j w
 unfold Aj;rw[c];nlinarith only[kw g (u3 (B/800)),u3 (Vxb-B/800*(∑i,y i*x i))]
lemma HU{δ B y E U R J:O}(z:B^2*δ=100)(c:2<=B) (u:0 < δ)(t:0<y)(j:0<=E)(r:0<=U)(d:R<=5) (e:(1+J*δ)*E<=y/1000):y+9*(J*(δ*E))<9*Aj B (δ*U) (δ*y) (δ*E) (δ^2*R*U):=by
 let v:(1-B)^2*(δ*E)<=100*E:=by rw[<-z,ks];exact kx (by nlinarith) (by positivity)
 let w:δ^2*R*U<=δ^2*5*U:=by gcongr
 unfold Aj;nlinarith only[e,t,j,v,kw w (u3 B),jk (λx=>x*y) z,jk (λx=>x*δ*U) z,kz u.le r]
variable {J h k X m:Z}{δ τ σ:O}{f:Qq}
def YN(τ:O)(a:o J->O)(k X h:Z)(b:o J)(f:Qq)(m:Z):=∑u:o h,ZY τ a k X f (univ.erase (b,u)) m^2*xp X m (b,u)
def Es(τ σ:O)(w:(o 1->O)->O)(a:o J->O)(k X h:Z) (b:o J)(f:Qq)(m:Z):=∑u:o h,∑v:o h,if u≠v then
  ZY τ a k X f ((univ.erase (b,u)).erase (b,v)) m^2 *Bf σ w X m (b,u)^2*xp X m (b,v) else 0
def Am(τ σ:O)(w:(o 1->O)->O)(a:o J->O)(k X h:Z) (b:o J)(B:O)(f:Qq)(m:Z):=Aj B (YN τ a k X h b (ZN (1-B) f) m) (YN τ a k X h b f m) (YN τ a k X h b (ZN 1 f) m) (Es τ σ w a k X h b (ZN (1-B) f) m)
lemma FJ(x:2<=X)(m:Z)(z:Zp J h):0<=xp X m z:=k2 (Ey _) (b9 x).le
lemma FK(z:Zp J h)(y:xp X m z≠0):(m+ZJ z).Prime:=by by_contra x;exact y (by simp[xp,Zg,x])
lemma Tt(x:2<=X)(u:X< m)(z:Zp J h)(y:(m+ZJ z).Prime):1<=xp X m z:=by
 rw[xp,Zg,kY y]
 exact(Vc (b9 x)).mpr (eh (by positivity) (mod_cast(show X<=m+ZJ z by omega)))
lemma Ts(y:0 < δ)(t:0<J):∀ᶠ X:Z in bg,∀m∈Ioc X (2*X),∀z:Zp J (aD δ X),xp X m z<=3/2:=by
 filter_upwards[Jy (J*δ) (by positivity),bh 2,(O.tendsto_log_atTop.comp uF).eventually (bh (2*nn 3))] with X u x v m w z
 change 2*nn 3<=nn X at v;let j:J*aD δ X<=X:=by apply kl _ u;apply pT;rw[eB,ks];exact kw (kF y.le x) (by positivity)
 let e:ZJ z<=J*aD δ X:=by apply kl _ (p2 _ z.1.isLt);rw[p5];exact pE z.2.isLt.le _
 apply kl (z5 (M:=m) (b:=ZJ z) (x:=3*X) x (by have:=(mem_Ioc.mp w).2;omega) (by omega))
 rw[jx (b9 x),eB,eE,nr (by norm_num) (by positivity)];linarith
lemma HX(a:o J->O)(t:dN τ k f)(r:τ<1) (R:σ<1)(w:(o 1->O)->O)(Q:uI w⊆aP 1 σ)(A:aE σ w 0=1) (x:2<=X)(v:X< m)(q:∀z:Zp J h,xp X m z<=3/2) (b:o J)(B:O)(c:a b=1-B):
 Am τ σ w a k X h b B f m<=ZY τ a k X f (univ:N (Zp J h)) m^2:=by
 unfold Am YN Es
 refine HT B _ (λi:o h=>xp X m (b,i)) (λi=>ZY τ a k X f (univ.erase (b,i)) m) (λi=>ZY τ a k X (ZN (1-B) f) (univ.erase (b,i)) m) (λi=>ZY τ a k X (ZN 1 f) (univ.erase (b,i)) m)
  (λi j=>ZY τ a k X (ZN (1-B) f) ((univ.erase (b,i)).erase (b,j)) m^2 *Bf σ w X m (b,i)^2*xp X m (b,j)) (λi=>FJ x m _) (λi=>q _) ?_ ?_
 ·intro i u
  let g:=FK _ u;let y:=Jn a t r x _ g v univ (dC _);simp[c] at y;exact⟨y.symm,y.trans (Ns a t r x _ g v _ B)⟩
 intro i j e;by_cases d:xp X m (b,j)=0
 ·simp[d]
 let l:=FK _ d;let y:=Jn a t r x _ l v (univ.erase (b,i)) (by simp[Ne.symm e]);simp[c] at y;rw[y]
 let S:xp X m (b,i)<=3/2*Bf σ w X m (b,i)^2:=by
  by_cases u:xp X m (b,i)=0
  ·rw[u];positivity
  rw[Bf,D7 x (v.trans_le (p6 _ _)) (FK _ u) _ R (jA _ _ Q),A,qp,q0]
  exact q _
 let H:=FJ x m (b,j);apply kl (kx (kw S (u3 _)) H);exact le_of_eq (by ring)
end
end
section
variable {J h k X m:Z}{δ τ σ:O}{f:Qq}
def BP(h m:Z)(b:o J):=∃u:o h,p1 (m+ZJ (b,u))
lemma Vj(a:o J->O)(w:(o 1->O)->O) (b:o J)(B:O)(x:¬BP h m b):Am τ σ w a k X h b B f m=0:=by
 have z (i:o h):xp X m (b,i)=0:=by by_contra y;exact x ⟨i,FK _ y⟩
 simp[Am,Aj,YN,Es,z]
lemma T2(T:N (o J))(M:T.card=9) (a:o J->O)(l:dN τ k f)(R:τ<1) (hs:σ<1)(w:(o 1->O)->O)(K:uI w⊆aP 1 σ)(hw:aE σ w 0=1) (y:2<=X)(d:X< m)(hu:∀z:Zp J h,xp X m z<=3/2) (B:O)(q:∀b,a b=if b∈T then 1-B else 1)
 (t:ZY τ a k X f (univ:N (Zp J h)) m^2 +9*(∑b,YN τ a k X h b (ZN 1 f) m)<∑b∈T,Am τ σ w a k X h b B f m):(∀b:o J,∀u:o h,(m+ZJ (b,u)).Prime->b∈T)/\∃b c:o J,b≠c/\BP h m b/\BP h m c:=by
 let Vxb:=ZY τ a k X f (univ:N (Zp J h)) m
 let V:=λb=>YN τ a k X h b (ZN 1 f) m;let Q:=λb=>Am τ σ w a k X h b B f m;change Vxb^2+9*(∑b,V b)<∑b∈T,Q b at t
 have A (b):0<=V b:=sum_nonneg λi _=>kz (u3 _) (FJ y _ _);have S (b) (x:b∈T):Q b<=Vxb^2:=HX a l R hs w K hw y d hu b B (by rw[q,kY x])
 let F:=sum_nonneg (s:=univ) (λb _=>A b);let j:Vxb^2<∑b∈T,Q b:=by linarith only[t,F]
 constructor
 ·intro b i v
  by_contra g;let e:Vxb=ZY τ a k X (ZN 1 f) (univ.erase (b,i)) m:=by unfold Vxb;rw[Jn a l R y _ v d _ (dC _)];simp[q,kX g]
  let E:Vxb^2<=V b:=by
   rw[e]
   exact kl (HB (u3 _) (Tt y d _ v)) (single_le_sum (f:=λu:o h=>ZY τ a k X (ZN 1 f) (univ.erase (b,u)) m^2*xp X m (b,u)) (λi _=>kz (u3 _) (FJ y m _)) (dC i))
  let hl:Vxb^2<=∑b,V b:=E.trans (single_le_sum (λb _=>A b) (dC b))
  let r:∑b∈T,Q b<=∑_b∈T,Vxb^2:=df S;rw[sum_const,M,qj] at r;norm_num at r;linarith only[r,hl,t,u3 Vxb]
 ·by_contra e
  obtain⟨b,x,v⟩:∃b∈T,BP h m b:=by by_contra! g;let hz:∑b∈T,Q b=0:=sum_eq_zero λb x=>Vj a w b B (g b x);linarith only[hz,j,u3 Vxb]
  rw[sum_eq_single_of_mem b x (λc _ U=>Vj a w c B (λH=>e ⟨c,b,U,H,v⟩))] at j
  exact(S b x).not_gt j
end
section
variable {J h k X:Z}{δ τ σ:O}{f:Qq}
lemma NB(X:Z)(F x:Z->O):Zk X (λm=>F m-x m)=Zk X F-Zk X x:=by
 simp[Zk,dk,Kz]
lemma Nt(τ:O)(a:o J->O)(k X h:Z)(b:o J)(f:Qq):Zk X (YN τ a k X h b f) =FF b h X (λS m=>ZY τ a k X f S m^2):=by
 unfold YN;rw[iW];rfl
lemma Nx(τ σ:O)(w:(o 1->O)->O)(a:o J->O)(k X h:Z) (b:o J)(f:Qq):Zk X (Es τ σ w a k X h b f) =Fk σ w b h X (λS m=>ZY τ a k X f S m^2):=by
 unfold Es;rw[iW]
 change _=∑i:o h,∑j:o h,if i≠j then
  Zk X (λm=>ZY τ a k X f ((univ.erase (b,i)).erase (b,j)) m^2 *Bf σ w X m (b,i)^2*xp X m (b,j)) else 0
 apply dU rfl;intro i _;rw[iW];apply dU rfl;intro j _;by_cases x:i=j
 ·simp[x,Zk]
 simp[x]
lemma FC(bv:dQ)(x:0 < δ)(u:0<=τ)(y:τ+τ<1/2) (a:o J->O)(b:o J)(z:dN τ k f):bf (λX=>Zk X (YN τ a k X (aD δ X) b f)) bg
  (𝓝 (δ*lZ (Xe a δ) k f)):=by
 simp[Nt];exact(T0 bv x u y b z).eval a k
lemma HC(bv:dQ)(x:0 < δ)(z:0<=τ)(d:0<=σ) (v:2*(τ+σ)<1/2)(a:o J->O)(b:o J)(B:O)(y:dN τ k f) (w:(o 1->O)->O)(g:Zc w)(t:G O ∞ w) (j:uI w⊆aP 1 σ):bf (λX=>Zk X (Am τ σ w a k X (aD δ X) b B f)) bg
  (𝓝 (Aj B (δ*lZ (Xe a δ) k (ZN (1-B) f)) (δ*lZ (Xe a δ) k f)
   (δ*lZ (Xe a δ) k (ZN 1 f)) (δ^2*fG w*lZ (Xe a δ) k (ZN (1-B) f)))):=by
 have u:=FC bv x z (by linarith) a b y;have e:=FC bv x z (by linarith) a b (An 1 y)
 have c:=FC bv x z (by linarith) a b (An (1-B) y);have r:=(HZ bv x z d v b (An (1-B) y) w g t j).eval a k;unfold Am;simp only[Aj,NB,kJ,T9,Nx]
 exact(((c.add (u.const_mul (B^2))).sub (e.const_mul ((1-B)^2))).const_mul (1/800)).sub ((u.add r).const_mul (3/2*(B/800)^2))
lemma Vb{l:O}(x:0<l)(k:Z)(f:Qq):0<=lZ l k f:=sum_nonneg λj _=>kz (by unfold Yy;positivity) (dw (λ_=>u3 _))
end
section
lemma T3{J k:Z}{δ τ σ:O}{f:Qq} (T:N (o J))(v:T.card=9)(bv:dQ)(x:0 < δ)(e:0<=τ)(hs:0<=σ) (A:2*(τ+σ)<1/2)(a:o J->O)(B:O) (U:∀b,a b=if b∈T then 1-B else 1) (z:dN τ k f)(K:f 0=0)(w:(o 1->O)->O)(hw:Zc w)
 (E:G O ∞ w)(r:uI w⊆aP 1 σ)(R:aE σ w 0=1)(H:lZ (Xe a δ) k f+9*((J:O)*(δ*lZ (Xe a δ) k (ZN 1 f))) <9*Aj B (δ*lZ (Xe a δ) k (ZN (1-B) f)) (δ*lZ (Xe a δ) k f)
   (δ*lZ (Xe a δ) k (ZN 1 f)) (δ^2*fG w*lZ (Xe a δ) k (ZN (1-B) f))):∀ᶠ X:Z in bg,∃m∈Ioc X (2*X),(∀b:o J,∀u:o (aD δ X),(m+ZJ (b,u)).Prime->b∈T)/\∃b c:o J,b≠c/\BP (aD δ X) m b/\BP (aD δ X) m c:=by
 let hj:0<J:=by let S:=card_le_univ T;rw[v,nt] at S;omega
 let d:=Ev T (λb _=>HC bv x e hs A a b B z w hw E r);let g:=Ev univ (λb _=>FC bv x e (by linarith) a b (An 1 z))
 let q:=(T1 J x e (by linarith) z K).eval a k;simp[sum_const,qj,v,eE] at d
 simp[sum_const,qj,card_univ,nt] at g;rw[qn] at q;let he:=(q.add (g.const_mul 9)).eventually_lt d H
 filter_upwards[he,Ts x hj,bh 2] with X l hu M
 by_contra! hn;apply l.not_ge;let F:=λm=>∑b∈T,Am τ σ w a k X (aD δ X) b B f m
 let y:=λm=>ZY τ a k X f (univ:N (Zp J (aD δ X))) m^2 +9*(∑b,YN τ a k X (aD δ X) b (ZN 1 f) m)
 let j:Zk X F<=Zk X y:=by
  apply Rh;intro m t;by_contra! h
  obtain⟨Q,b,c,i,hb,hc⟩:=T2 T v a z (by linarith) (by linarith)
   w r R M (mem_Ioc.mp t).1 (hu m t) B U h
  exact hn m t Q b c i hb hc
 unfold F y at j;rw[iW,T9,kJ,iW] at j;exact j
lemma grid:Sampling.NineBlocks.Zf:=by
 intro B R J T S;let δ:=100/B^2;let K:1<B:=by linarith
 let x:0 < δ:=by unfold δ;positivity
 let a (b:o J):=if b∈T then 1-B else 1;let l:=Xe a δ
 let z:0<l:=by
  obtain⟨b,r⟩:=card_pos.mp (by omega:0<T.card)
  refine q2 x (sum_pos' (λi _=>u3 _) ⟨b,dC b,?_⟩);simp[a,kY r];exact sq_pos_of_ne_zero (by linarith)
 let τ:O:=1/200;let e:0 < τ:=by norm_num[τ]
 let t:0<1000*(1+(J:O)*δ):=by positivity
 obtain⟨k,f,j,Q,u,H⟩:=Weights.QG z e (div_pos z t)
 change dN τ k f at j;change 0<lZ l k f at u;let v:l*lZ l k (ZN 1 f)/lZ l k f<=l/(1000*(1+(J:O)*δ)):=by simpa only[lZ,Yy,fG,ZN,f8,qn] using! H
 let c:(1+(J:O)*δ)*lZ l k (ZN 1 f)<=lZ l k f/1000:=by apply le_of_mul_le_mul_left _ z;rw[jr u t] at v;linarith only[v]
 obtain⟨w,E,q,g,d,F⟩:=T4;let A:B^2*δ=100:=by unfold δ;field_simp
 exact T3 T S Distribution.FR x e.le (by norm_num:(0:O)<=0.24) (by norm_num[τ])
  a B (λ_=>rfl) j Q w E q g d
  (HU A R x u (Vb z k _) (Vb z k _) F c)
end
end
end
end Grid
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1.H1 := by
 refine ⟨8,?_⟩
 intro b h m
 exact Sampling.NineBlocks.ZD Grid.grid b h m.monotone

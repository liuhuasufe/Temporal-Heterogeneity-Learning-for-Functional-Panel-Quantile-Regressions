#################################################################################################
#### Simulation for Temporal Heterogeneity Learning for Functional Panel Quantile Regressions ###
#################################################################################################

rm(list=ls())

###########################
#### Package  
###########################

library(conquer)
library(phtt)
library(progress)
library(xtable)
library(NbClust)
library(mclust)
library(quantreg)
library(changepoint)

###########################
#### Functions  
###########################

conquer_alt <- function(y, basis_mat, pred_points = basis_mat, tau=0.5, 
                        B=200, conf_level=0.95) {
  #set.seed(seed)
  n <- length(y)
  p <- ncol(basis_mat)
  m <- nrow(pred_points)
  
  # 拟合一次，得到系数估计
  rq_fit <- quantreg::rq(y ~ basis_mat, tau = tau)
  coef_hat <- coef(rq_fit)[-1]  # p x 1
  
  # Bootstrap储存矩阵
  boot_coefs <- matrix(NA, nrow=B, ncol=p)
  
  for (b in 1:B) {
    idx_b <- sample(1:n, n, replace=TRUE)
    y_b <- y[idx_b]
    basis_b <- basis_mat[idx_b, , drop=FALSE]
    fit_b <- tryCatch(
      quantreg::rq(y_b ~ basis_b, tau=tau),
      error = function(e) NULL
    )
    if (!is.null(fit_b)) {
      boot_coefs[b, ] <- coef(fit_b)[-1]
    }
  }
  boot_coefs <- boot_coefs[complete.cases(boot_coefs), , drop=FALSE]
  
  # 协方差矩阵估计
  cov_mat <- cov(boot_coefs)
  
  # 函数估计值，用预测点的基函数矩阵
  alpha_hat <- pred_points %*% coef_hat   # m x 1
  
  # 标准误
  var_alpha <- diag((pred_points %*% cov_mat) %*% t(pred_points))
  se_alpha <- sqrt(var_alpha)
  
  # 点估计置信区间
  z_val <- qnorm(1 - (1 - conf_level)/2)
  CI_lower <- alpha_hat - z_val * se_alpha
  CI_upper <- alpha_hat + z_val * se_alpha
  
  # simultaneous CI: 用bootstrap最大绝对偏差法估计临界值
  #cv_q = sqrt(2*log(6)) - (1/sqrt(2*log(6)))*(log(-0.5*log(0.95))+0.5*(log(log(6))+log(4*pi)))
  #cv_q = sqrt(2*log(6)) - (1/sqrt(2*log(6)))*(log(0.025)+0.5*(log(log(6))+log(4*pi)))
  cv_q=1.96
  
  CI_lower_s <- alpha_hat - cv_q * se_alpha
  CI_upper_s <- alpha_hat + cv_q * se_alpha
  
  list(
    coef = coef_hat,
    cov = cov_mat,
    alpha_hat = alpha_hat,
    se_alpha = se_alpha,
    CI_lower = CI_lower,
    CI_upper = CI_upper,
    CI_lower_s = CI_lower_s,
    CI_upper_s = CI_upper_s,
    boot_coefs = boot_coefs
  )
}


selectK <- function(alpha_hat, Xobs, ybreve, z1,z2, beta1_hat,beta2_hat, tau, K_seq, xgrid, n, m_hat) {
  T <- ncol(alpha_hat)
  dst_bs2 <- sapply(1:(T-1), function(s) sum((alpha_hat[,s+1]-alpha_hat[,s])^2)/length(xgrid))
    best_BIC <- Inf
  best_K <- NA
  best_cutpoints <- NULL
  best_G <- NULL
  R1 <- c()
  R2 <- c()
  
  for (K in K_seq) {
    # 找 K-1 个切点（这里用变化量最大的位置，保证连续）
    cut_idx <- sort((order(dst_bs2, decreasing = TRUE))[1:(K-1)])
    G_list <- list()
    start <- 1
    for (i in 1:(K-1)) {
      G_list[[i]] <- start:cut_idx[i]
      start <- cut_idx[i]+1
    }
    G_list[[K]] <- start:T
    
    # 拟合每组模型，计算组内残差平方和
    RSS_total <- 0
    p_total <- 0
    
    mean_t = array(data = NA,c(T,n,length(xgrid)))
    for(s in 1:T){mean_t[s,,] = matrix(colSums(Xobs[s,,])/nrow(Xobs[s,,]),n,length(xgrid),byrow=T)}
    
    for (k in 1:K) {
      Gk <- G_list[[k]]
      meank = mean_t[Gk,,]
      if(length(Gk)==1){RSS_total=Inf;break}
      meanGk = array(data = NA,c(1,n,length(xgrid)))
      for(i in 1:n){meanGk[,i,] = matrix((colSums(meank[,i,]))/nrow(meank[,i,]),1,length(xgrid),byrow=T)}
      
      Xc_k = array(data = NA,c(T,n,length(xgrid)))
      for (s in 1:T){
        if(s %in% Gk){Xc_k[s,,]<- Xobs[s,,]-meanGk[1,,]}
      }
      if(length(Gk)>1) {Xk<-apply(aperm(Xc_k[Gk,,],c(2,1,3)), 3, rbind)}
      if(length(Gk)==1) {Xk<-X[Gk,,]}

      #Xc_k <- X[Gk,,] - array(colMeans(X[Gk,,], 1), dim = c(length(Gk), n, length(xgrid)))
      Sigktilde<-t(Xk)%*%Xk/(dim(Xk)[1]*length(xgrid)) ; 
      m_tilde<-max(2,suppressWarnings(c(as.list(OptDim(t(Xk),criteria = "ER"))[[1]]$`Optimal Dimension`)))
      Phiktilde<-eigen(Sigktilde)$vectors[,1:(m_tilde)]*(length(xgrid)^(1/2)) #  
      Thktilde<-Xk%*%Phiktilde/length(xgrid)
      yktilde<-c((ybreve[,Gk]-z1[,Gk]%*%diag(beta1_hat[Gk],length(Gk))-z2[,Gk]%*%diag(beta2_hat[Gk],length(Gk))))
      Modk<-conquer(Thktilde,yktilde,tau = tau,kernel = "parabolic",ci="asymptotic")
      
      #Mod_k <- conquer(Th_k, yk, tau=tau, kernel="parabolic", ci="asymptotic")
      u <- Modk$residual
      check_loss <- sum(u * (tau - (u < 0)))
      #check_loss = sum(Modk$residual^2)
      RSS_total <- RSS_total + check_loss
      #p_total <- p_total + m_tilde
    }
    
    # BIC
    BIC <- log(RSS_total/(n*T)) + (K)*log(n*T)/(n*T)
    R1 <- c(R1,log(RSS_total/(n)))
    #R2 <- c(R2,(0.1*K^3+K)*log(n*T)/(n*T))
    #if(K>2){
    #  RSS_prev <- R1[K-2]
    #  RSS_curr <- R1[K-1]
    #  if ((RSS_prev - RSS_curr) / RSS_prev < 0.05) {
    #    cat("Relative RSS drop < 5%, stop at K =", K_seq[K-1], "\n")
    #    best_K <- K_seq[K-1]
    #    break
    #  }
    #}
    print(BIC)
    #print(list(RSS_total=RSS_total, cut_idx=cut_idx))
    
    if (BIC < best_BIC) {
      best_BIC <- BIC
      best_K <- K
      best_cutpoints <- cut_idx
      best_G <- G_list
    }
  }

  
  
  return(list(K_hat=best_K, cutpoints=best_cutpoints, G_list=best_G, BIC=best_BIC))
}

######################################
## Functions (End)
######################################

######################################
## Setup: 
######################################

Sc<-2
mcreps=500
n<-200
T<-100

######################################
## Setup (End)
######################################

######################################
### Paramters & Scenarios:
######################################

xgrid<-seq(0,1,length.out=100)
tau<-c(0.4,0.5,0.6)
alpha0=5*cos(seq(1,T)/pi)
beta1=5*sin(seq(1,T)/pi) # needs to be time invariant!!
beta2=6*cos(seq(1,T)/(2*pi))
alpha2<-function(s) {-s*2+8*s^2+5*s^3+2*sin(s*8)}
alpha3<-function(s) {8.5*(-s*2+sin(6*s))}
if (Sc==1) {alpha1<-function(s) {sqrt(2)*sin(pi*s/2)-s^3/2+sqrt(18)*sin(3*pi*s/2)}}
if (Sc==2) {alpha1<-function(s) {2.5*(s*8-4*s^2-5*s^3+2*sin(s*8))} }
alpha4<-function(s){(s+1)/(s+1)}

######################################
### Paramters & Scenarios (End)
######################################


#######################################
## Data Generating Propcess:
#######################################
phi<-function(j,s) {sqrt(2)*sin((j-1/2)*pi*s)}
product1<-function(j,s) {phi(j=j,s)*alpha1(s)}
product2<-function(j,s) {phi(j=j,s)*alpha2(s)}
product3<-function(j,s) {phi(j=j,s)*alpha3(s)}
product4<-function(j,s) {phi(j=j,s)*alpha4(s)}
inner1<-function(j) {integrate(function(s) product1(j=j,s),0,1)$value}
inner2<-function(j) {integrate(function(s) product2(j=j,s),0,1)$value}
inner3<-function(j) {integrate(function(s) product3(j=j,s),0,1)$value}
inner4<-function(j) {integrate(function(s) product4(j=j,s),0,1)$value}
M=20 # that many summands for X 
I1<-mapply(inner1,j=1:M)
I2<-mapply(inner2,j=1:M)
I3<-mapply(inner3,j=1:M)
I4<-mapply(inner4,j=1:M)
sqrtlambda<-function(j) {((j-1/2)*pi)^(-1)} # Eigenvalues
sqL<-mapply(sqrtlambda,j=1:M)
Th<- function(it) {sqL*rnorm(M)} # M-vector of scores / function of it creates ability to repeat draws
#######################################
## Data Generating Propcess (End)
#######################################

###################################################
######## Monte Carlo 
###################################################

pb <- progress_bar$new(total = mcreps)

for (k in 1:3){
  #######################################
  ### Storage of Results:
  #######################################
  #k=1
  CError<-rep(NA,mcreps)
  CError_TH<-rep(NA,mcreps)
  ErKm<-rep(NA,mcreps)
  K_hat<-rep(NA,mcreps)
  InterceptMC<-matrix(NA,mcreps,T)
  Beta1MC<-matrix(NA,mcreps,T)
  Beta2MC<-matrix(NA,mcreps,T)
  AlphaMC<-array(NA,dim=c(mcreps,3,length(xgrid)))
  CI_boot_up<-array(NA,dim=c(mcreps,3,length(xgrid)))
  CI_boot_low<-array(NA,dim=c(mcreps,3,length(xgrid)))
  CI_boot_up_s<-array(NA,dim=c(mcreps,3,length(xgrid)))
  CI_boot_low_s<-array(NA,dim=c(mcreps,3,length(xgrid)))
  
  CI_up<-array(NA,dim=c(mcreps,T,length(xgrid)))
  CI_low<-array(NA,dim=c(mcreps,T,length(xgrid)))
  CI_up_s<-array(NA,dim=c(mcreps,T,length(xgrid)))
  CI_low_s<-array(NA,dim=c(mcreps,T,length(xgrid)))
  
  A1 <- matrix(NA,nrow = mcreps,ncol = length(xgrid))
  A2 <- matrix(NA,nrow = mcreps,ncol = length(xgrid))
  A3 <- matrix(NA,nrow = mcreps,ncol = length(xgrid))
  
  CP1 = array(0,10)
  CP1_s = array(0,10)
  CP2 = array(0,10)
  CP2_s = array(0,10)
  CP3 = array(0,10)
  CP3_s = array(0,10)
  
  CP01 = matrix(0,mcreps,length(xgrid))
  CP01_s = matrix(0,mcreps,length(xgrid))
  CP02 = matrix(0,mcreps,length(xgrid))
  CP02_s = matrix(0,mcreps,length(xgrid))
  CP03 = matrix(0,mcreps,length(xgrid))
  CP03_s = matrix(0,mcreps,length(xgrid))
  
  dd=0
  KKK <- c()
  for (r in 1:mcreps){
    print(r)
    ###############################################################################
    ####### Random Number Generation (Beginning)
    ###############################################################################
    ThM<-array(NA,dim=c(T,n,M))
    for (t in 1:T) {ThM[t,,]<-t(mapply(Th,it=1:n))}
    
    Xobs<-array(NA,dim=c(T,n,length(xgrid))) # 'Observed' X-values
    PhiEval<-matrix(NA,length(xgrid),M)
    fctl<-matrix(NA,n,T)  # Functional (including regimes already)
    
    for (j in 1:M){ PhiEval[,j]<-phi(j=j,s=xgrid) } # True Basis Functions evaluated at xgrid
    eps<-matrix(rnorm(n*T,0,sqrt(0.5)),n,T)
    for (t in 1:T){
      Xobs[t,,]<-ThM[t,,]%*%t(PhiEval)    # observed X-values on xgrid
      if (t<=(T/3)) {fctl[,t]<-t(I1)%*%t(ThM[t,,])+t(I4)%*%t(ThM[t,,])*eps[,t]} # functionals in 1st regime
      if (t>(T/3) & t<=(2*T/3) ) {fctl[,t]<-t(I2)%*%t(ThM[t,,])+t(I4)%*%t(ThM[t,,])*eps[,t]} # functionals in 2nd regime
      if (t>(2*T/3)) {fctl[,t]<-t(I3)%*%t(ThM[t,,])+t(I4)%*%t(ThM[t,,])*eps[,t]} # functionals in 3rd regime
    }
    
    #case1  eps follows a standard normal distribution
    #eps<-matrix(rnorm(n*T),n,T)
    #epsilon = eps - qnorm(tau[k])
    z1<-matrix(rnorm(n*T),n,T)
    z2<-matrix(runif(n*T,-1,1),n,T)
    #y<-matrix(rep(alpha0,n),n,T,byrow=T)+fctl+z%*%diag(beta,T)+epsilon
    y<-matrix(rep(alpha0,n),n,T,byrow=T)+fctl+z1%*%diag(beta1,T)+z2%*%diag(beta2,T)+z1*eps
    ###############################################################################
    ####### Random Number Generation (End)
    ###############################################################################
    
    
    ###############################################################################
    ####### 1st Stage Estimation (Beginning)
    ###############################################################################  
    alpha0_hat<-colMeans(y)  
    InterceptMC[r,]<-(alpha0_hat-alpha0)/alpha0
    #ybreve<-y-matrix(rep(alpha0_hat,n),n,T,byrow=T) # subtract timespecific means (note: rows=i / cols= t)
    ybreve<-y
    z1<-z1-matrix(colSums(z1)/nrow(z1),n,T,byrow=T) ## Demean z
    z1<-z1
    z2<-z2-matrix(colSums(z2)/nrow(z2),n,T,byrow=T) ## Demean z
    z2<-z2
    #espilon<-epsilon-matrix(colSums(epsilon)/nrow(epsilon),n,T,byrow=T) ## Demean eps
    #espilon<-epsilon
    for (s in 1:T){Xobs[s,,]<- Xobs[s,,]-matrix(colSums(Xobs[s,,])/nrow(Xobs[s,,]),n,length(xgrid),byrow=T)} ## Demean X
    
    Sig<-array(NA,dim=c(T,length(xgrid),length(xgrid)))
    ## Implementation of Information Criteria (t-wise):
    m_data<-rep(NA,T)
    for (t in 1:T) {
      Sig[t,,]<-t(Xobs[t,,])%*%Xobs[t,,]/(n*length(xgrid))
      suppressWarnings(m_data[t]<-c(as.list(OptDim(t(Xobs[t,1:n,]),criteria = "ER"))[[1]]$`Optimal Dimension`))
    } 
    
    
    m_hat<-max(round(mean(m_data)),2)
    Phi_hat<-array(NA,dim=c(T,length(xgrid),m_hat))
    Lmbd<-matrix(NA,T,m_hat)
    for (t in 1:T) {  
      Phi_hat[t,,]<-eigen(Sig[t,,])$vectors[,1:m_hat]*(length(xgrid)^(1/2))
      Lmbd[t,]<-eigen(Sig[t,,])$values[1:m_hat]
    }
    Theta_hat<-array(NA,dim=c(T,n,m_hat))
    for (t in 1:T) {
      for (i in 1:n){
        for (j in 1:m_hat){
          Theta_hat[t,i,j]<- t(Xobs[t,i,])%*%Phi_hat[t,,j]/length(xgrid) # Riemann Approx to integral
        }
      }
    }
    
    Mod<-function(t){conquer(cbind(z1[,t],z2[,t],Theta_hat[t,,]),t(t(ybreve[,t])),
                             tau = tau[k],kernel = "parabolic",ci="both")}
    SigEps<-mapply(function(t){sum(Mod(t=t)$residual^2)/(n-m_hat-1)},t=1:T)
    coef_hat<-function(t) { Mod(t=t)$coeff} 
    Coef_Hat<-mapply(coef_hat,1:T)
    beta1_hat<-Coef_Hat[2,]
    beta2_hat<-Coef_Hat[3,]
    a_hat<-Coef_Hat[4:(m_hat+3),]
    
    cv_q = sqrt(2*log(16)) - (1/sqrt(2*log(16)))*(log(-0.5*log(0.95))+0.5*(log(log(16))+log(4*pi)))
    a_hat_d<-matrix(NA,m_hat,T)
    for (t in 1:T) {  a_hat_d[,t]<-a_hat[,t]*(Lmbd[t,]^(1/2))/(SigEps[t]^(1/2))}
    
    alph_d<-matrix(NA,length(xgrid),T)
    for(t in 1:T) {  alph_d[,t]<-Phi_hat[t,,]%*%a_hat_d[,t]}
    
    alpha_hat<-matrix(NA,length(xgrid),T)
    sgm <- array(data=NA,T)
    for(t in 1:T) {  
      alpha_hat[,t]<-Phi_hat[t,,]%*%a_hat[,t]
      sgm <- sqrt(diag(Phi_hat[t,,] %*% diag(abs(a_hat[,t]-Mod(t=t)$perCI[3:(m_hat+2),1])/1.96) %*% t(Phi_hat[t,,])))
      CI_up[r,t,] <- alpha_hat[,t] + 1.96 * sgm
      CI_low[r,t,] <- alpha_hat[,t] - 1.96 * sgm
      CI_up_s[r,t,] <- alpha_hat[,t] + cv_q * sgm
      CI_low_s[r,t,] <- alpha_hat[,t] - cv_q * sgm
    }

    ################################################################
    ## 2nd stage  (Beginning)
    ################################################################
    ###########    BIC    #############
    Ds_bs2<-function(s2) {sum((alpha_hat[,s2+1]-alpha_hat[,s2])^2)/length(xgrid)}
    dst_bs2<-mapply(Ds_bs2,s2=1:(T-1))
    ord = order(dst_bs2)
    cpt = cpt.meanvar(dst_bs2,method="PELT", penalty="Manual",pen.value=n)
    k_hat = ncpts(cpt)+1
    print(k_hat)
    KKK = c(KKK,k_hat)
    
    G1<-c(1:min(ord[T-1],ord[T-2]));n1<-length(G1)
    if(length(G1)==1){print("G1==1");dd = dd+1;next()}
    G2<-c((min(ord[T-1],ord[T-2])+1):max(ord[T-1],ord[T-2]));n2<-length(G2)
    if(length(G2)==1){print("G2==1");dd = dd+1;next()}
    G3<-c((max(ord[T-1],ord[T-2])+1):T);n3<-length(G3)
    if(length(G3)==1){print("G3==1");dd = dd+1;next()}
    
    #######################  END  ###################################
    
    g1star<-1:floor((T/3))
    g2star<-(tail(g1star,1)+1):floor(2*T/3)  #(T/2+1):(T)
    g3star<-(tail(g2star,1)+1):T
    
    CError[r]<-length(which(!G1%in%g1star))+length(which(!G2%in%g2star))+length(which(!G3%in%g3star))
    K_hat[r]<-NbClust(t(alpha_hat[1:length(xgrid),]), distance = "euclidean", min.nc=2, max.nc=8,method = "complete", index = "ch")$Best.nc["Number_clusters"]
    kmclst<-Mclust(t(a_hat),3,verbose=FALSE)$classification
    g1km<-which(kmclst==1)
    g2km<-which(kmclst==2)
    g3km<-which(kmclst==3)
    e1km<-min(c(length(which(!g1km%in%g1star)),length(which(!g1km%in%g2star)),length(which(!g1km%in%g3star))))
    e2km<-min(c(length(which(!g2km%in%g1star)),length(which(!g2km%in%g2star)),length(which(!g2km%in%g3star))))
    e3km<-min(c(length(which(!g3km%in%g1star)),length(which(!g3km%in%g2star)),length(which(!g3km%in%g3star))))
    ErKm[r]<-(e1km+e2km+e3km)
    
    Ds_TH<-function(s2) {sum((alph_d[,1]-alph_d[,s2])^2)/length(xgrid)} # Riemann Approx
    dst_TH<-mapply(Ds_TH,s2=1:T)
    tau_TH<-qchisq(p=.99,df=m_hat)/(n/2)
    G1_TH<-which(dst_TH<tau_TH) ; n1_TH<-length(G1_TH)
    G2or3_TH<-which(dst_TH>=tau_TH) 
    Ds2or3_TH<-function(s2) {sum((alph_d[,g2star[1]]-alph_d[,s2])^2)/length(xgrid)} # Riemann Approx
    dst2or3_TH<-mapply(Ds2or3_TH,s2=G2or3_TH)
    G2_TH<-G2or3_TH[which(dst2or3_TH<tau_TH)] ; n2_TH<-length(G2_TH)
    G3_TH<-G2or3_TH[which(dst2or3_TH>=tau_TH)] ; n3_TH<-length(G3_TH)
    
    CError_TH[r]<-length(which(!G1_TH%in%g1star))+length(which(!G2_TH%in%g2star))+length(which(!G3_TH%in%g3star))
    
    
    ################################################################
    ## 2nd stage  (End)
    ################################################################
    
    ################################################################
    ## 3rd stage  (Beginning)
    ################################################################
    
    m_tilde<-c(NA,NA,NA); #c(NA,NA)
    mean_t = array(data = NA,c(T,n,length(xgrid)))
    for(s in 1:T){mean_t[s,,] = matrix(colSums(Xobs[s,,])/nrow(Xobs[s,,]),n,length(xgrid),byrow=T)}
    mean1 = mean_t[G1,,]
    mean2 = mean_t[G2,,]
    mean3 = mean_t[G3,,]
    meanG1 = array(data = NA,c(1,n,length(xgrid)))
    meanG2 = array(data = NA,c(1,n,length(xgrid)))
    meanG3 = array(data = NA,c(1,n,length(xgrid)))
    for(i in 1:n){meanG1[,i,] = matrix((colSums(mean1[,i,]))/nrow(mean1[,i,]),1,length(xgrid),byrow=T)}
    for(i in 1:n){meanG2[,i,] = matrix((colSums(mean2[,i,]))/nrow(mean2[,i,]),1,length(xgrid),byrow=T)}
    for(i in 1:n){meanG3[,i,] = matrix((colSums(mean3[,i,]))/nrow(mean3[,i,]),1,length(xgrid),byrow=T)}
    
    Xc = array(data = NA,c(T,n,length(xgrid)))
    for (s in 1:T){
      if(s %in% G1){Xc[s,,]<- Xobs[s,,]-meanG1[1,,]}
      if(s %in% G2){Xc[s,,]<- Xobs[s,,]-meanG2[1,,]}
      if(s %in% G3){Xc[s,,]<- Xobs[s,,]-meanG3[1,,]}
    }
    
    if(length(G1)>1) {Xobs1<-apply(aperm(Xc[G1,,],c(2,1,3)), 3, rbind)}
    if(length(G2)>1) {Xobs2<-apply(aperm(Xc[G2,,],c(2,1,3)), 3, rbind)}
    if(length(G3)>1) {Xobs3<-apply(aperm(Xc[G3,,],c(2,1,3)), 3, rbind)}
    
    if(length(G1)==1) {Xobs1<-Xobs[G1,,]}
    if(length(G2)==1) {Xobs2<-Xobs[G2,,]}
    if(length(G3)==1) {Xobs3<-Xobs[G3,,]}
    
    #T*T
    Sig1tilde<-t(Xobs1)%*%Xobs1/(dim(Xobs1)[1]*length(xgrid)) ; 
    Sig2tilde<-t(Xobs2)%*%Xobs2/(dim(Xobs2)[1]*length(xgrid)) ; 
    Sig3tilde<-t(Xobs3)%*%Xobs3/(dim(Xobs3)[1]*length(xgrid)) ; 
    
    
    m_tilde[1]<-max(2,suppressWarnings(c(as.list(OptDim(t(Xobs1),criteria = "ER"))[[1]]$`Optimal Dimension`)))
    m_tilde[2]<-max(2,suppressWarnings(c(as.list(OptDim(t(Xobs2),criteria = "ER"))[[1]]$`Optimal Dimension`)))
    m_tilde[3]<-max(2,suppressWarnings(c(as.list(OptDim(t(Xobs3),criteria = "ER"))[[1]]$`Optimal Dimension`)))
    
    
    Phi1tilde<-eigen(Sig1tilde)$vectors[,1:(m_tilde[1])]*(length(xgrid)^(1/2)) #  
    Phi2tilde<-eigen(Sig2tilde)$vectors[,1:(m_tilde[2])]*(length(xgrid)^(1/2)) # 
    Phi3tilde<-eigen(Sig3tilde)$vectors[,1:(m_tilde[3])]*(length(xgrid)^(1/2)) #
    
    #Theta
    Th1tilde<-Xobs1%*%Phi1tilde/length(xgrid)
    Th2tilde<-Xobs2%*%Phi2tilde/length(xgrid)
    Th3tilde<-Xobs3%*%Phi3tilde/length(xgrid)
    
    ### 1st Regime
    y1tilde<-c((ybreve[,G1]-z1[,G1]%*%diag(beta1_hat[G1],length(G1))-z2[,G1]%*%diag(beta2_hat[G1],length(G1))))
    Mod1<-conquer(Th1tilde,y1tilde,tau = tau[k],kernel = "parabolic",ci="both")
    Mod11<-conquer_alt(y1tilde,Th1tilde,Phi1tilde,tau = tau[k])
    SigEps<-mapply(function(t){sum(Mod1$residual^2)/(n-m_hat-1)},t=1:T)
    a1_hat<-Mod1$coeff[2:(m_tilde[1]+1)]
    alpha1tilde<-Phi1tilde%*%a1_hat
    sgm1 <- sqrt(diag(Phi1tilde %*% diag(abs(Mod1$asyCI[2:(m_tilde[1]+1),2]-Mod1$asyCI[2:(m_tilde[1]+1),1])/(2*2)) %*% t(Phi1tilde)))
    CI_boot_up[r,1,] <- Mod11$CI_upper
    CI_boot_low[r,1,] <- Mod11$CI_lower
    CI_boot_up_s[r,1,] <- Mod11$CI_upper_s
    CI_boot_low_s[r,1,] <- Mod11$CI_lower_s
    
    ### 2nd Regime
    y2tilde<-c((ybreve[,G2]-z1[,G2]%*%diag(beta1_hat[G2],length(G2))-z2[,G2]%*%diag(beta2_hat[G2],length(G2))))
    Mod2<-conquer(Th2tilde,y2tilde,tau = tau[k],kernel = "parabolic",ci="both")
    Mod21<-conquer_alt(y2tilde,Th2tilde,Phi2tilde,tau = tau[k])
    SigEps<-mapply(function(t){sum(Mod2$residual^2)/(n-m_hat-1)},t=1:T)
    a2_hat<-Mod2$coeff[2:(m_tilde[2]+1)]
    alpha2tilde<-Phi2tilde%*%a2_hat
    sgm2 <- sqrt(diag(Phi2tilde %*% diag(abs(Mod2$asyCI[2:(m_tilde[2]+1),2]-Mod2$asyCI[2:(m_tilde[2]+1),1])/4) %*% t(Phi2tilde)))
    CI_boot_up[r,2,] <- Mod21$CI_upper
    CI_boot_low[r,2,] <- Mod21$CI_lower
    CI_boot_up_s[r,2,] <- Mod21$CI_upper_s
    CI_boot_low_s[r,2,] <- Mod21$CI_lower_s
    
    ### 3rd Regime
    y3tilde<-c((ybreve[,G3]-z1[,G3]%*%diag(beta1_hat[G3],length(G3))-z2[,G3]%*%diag(beta2_hat[G3],length(G3))))
    Mod3<-conquer(Th3tilde,y3tilde,tau = tau[k],kernel = "parabolic",ci="both")
    Mod31<-conquer_alt(y3tilde,Th3tilde,Phi3tilde,tau = tau[k])
    SigEps<-mapply(function(t){sum(Mod3$residual^2)/(n-m_hat-1)},t=1:T)
    a3_hat<-Mod3$coeff[2:(m_tilde[3]+1)]
    alpha3tilde<-Phi3tilde%*%a3_hat
    sgm3 <- sqrt(diag(Phi3tilde %*% diag(abs(Mod3$asyCI[2:(m_tilde[3]+1),2]-Mod3$asyCI[2:(m_tilde[3]+1),1])/4) %*% t(Phi3tilde)))
    CI_boot_up[r,3,] <- Mod31$CI_upper
    CI_boot_low[r,3,] <- Mod31$CI_lower
    CI_boot_up_s[r,3,] <- Mod31$CI_upper_s
    CI_boot_low_s[r,3,] <- Mod31$CI_lower_s
    ################################################################
    ## 3rd stage  (End)
    ################################################################
    
    
    ################################################################
    ## 4th stage  (Beginning)
    ################################################################
    
    Beta1MC[r,]<-(beta1_hat-beta1-rep(1,T)*qnorm(tau[k]))
    Beta2MC[r,]<-(beta2_hat-beta2)
    AlphaMC[r,1,]<-alpha1tilde
    AlphaMC[r,2,]<-alpha2tilde
    AlphaMC[r,3,]<-alpha3tilde
    
    
    ################################################################
    ## 4th stage  (End)
    ################################################################
    A1_true = alpha1(xgrid)+alpha4(xgrid)*qnorm(tau[k],0,sqrt(0.05))
    A2_true = alpha2(xgrid)+alpha4(xgrid)*qnorm(tau[k],0,sqrt(0.05))
    A3_true = alpha3(xgrid)+alpha4(xgrid)*qnorm(tau[k],0,sqrt(0.05))
    
    
    for(j in 1:10){
    points1 = sort(sample(10:90, 20))
    points2 = sort(sample(10:90, 20))
    points3 = sort(sample(10:90, 20))
    
    CP1[j] = sum(A1_true[points1]<=CI_boot_up[r,1,points1] & A1_true[points1]>=CI_boot_low[r,1,points1])/length(points1) + CP1[j]
    CP1_s[j] = floor(sum(A1_true[points1]<=CI_boot_up_s[r,1,points1] & A1_true[points1]>=CI_boot_low_s[r,1,points1])/length(points1)) + CP1_s[j]
    CP2[j] = sum(A2_true[points2]<=CI_boot_up[r,2,points2] & A2_true[points2]>=CI_boot_low[r,2,points2])/length(points2) + CP2[j]
    CP2_s[j] = floor(sum(A2_true[points2]<=CI_boot_up_s[r,2,points2] & A2_true[points2]>=CI_boot_low_s[r,2,points2])/length(points2)) + CP2_s[j]
    CP3[j] = sum(A3_true[points3]<=CI_boot_up[r,3,points3] & A3_true[points3]>=CI_boot_low[r,3,points3])/length(points3) + CP3[j]
    CP3_s[j] = floor(sum(A3_true[points3]<=CI_boot_up_s[r,3,points3] & A3_true[points3]>=CI_boot_low_s[r,3,points3])/length(points3)) + CP3_s[j]
    }
    
    CP01[r,] = A1_true<=CI_boot_up[r,1,] & A1_true>=CI_boot_low[r,1,]
    CP01_s[r,] = A1_true<=CI_boot_up_s[r,1,] & A1_true>=CI_boot_low_s[r,1,]
    CP02[r,] = A2_true<=CI_boot_up[r,2,] & A2_true>=CI_boot_low[r,2,]
    CP02_s[r,] = A2_true<=CI_boot_up_s[r,2,] & A2_true>=CI_boot_low_s[r,2,]
    CP03[r,] = A3_true<=CI_boot_up[r,3,] & A3_true>=CI_boot_low[r,3,]
    CP03_s[r,] = A3_true<=CI_boot_up_s[r,3,] & A3_true>=CI_boot_low_s[r,3,]
    
  }
  
  A1nrm<-integrate(function(u) {(alpha1(u)+alpha4(u)*qnorm(tau[k]))^2},lower=0,upper=1)$value
  A2nrm<-integrate(function(u) {(alpha2(u)+alpha4(u)*qnorm(tau[k]))^2},lower=0,upper=1)$value
  A3nrm<-integrate(function(u) {(alpha3(u)+alpha4(u)*qnorm(tau[k]))^2},lower=0,upper=1)$value
  
  ############### Save Results:
  
  mCerror<-(CError)/T
  mCerror_TH<-(CError_TH)/T
  mfc<-function(x)  {sum(x^2)/length(x)}
  B1bias<-(mapply(function(s){sum(Beta1MC[s,])/length(Beta1MC[s,])}, s=1:nrow(Beta1MC)))
  B1Error<-(mapply(function(s) {mfc(Beta1MC[s,])},s=1:nrow(Beta1MC)))
  B2bias<-(mapply(function(s){sum(Beta2MC[s,])/length(Beta2MC[s,])}, s=1:nrow(Beta2MC)))
  B2Error<-(mapply(function(s) {mfc(Beta2MC[s,])},s=1:nrow(Beta2MC)))
  
  A0Error<-(mapply(function(s) {mfc(InterceptMC[[s]])},s=1:length(InterceptMC)))^2
  A1 = na.omit(AlphaMC[,1,])
  A2 = na.omit(AlphaMC[,2,])
  A3 = na.omit(AlphaMC[,3,])
  Alph1Err<-A1-matrix(rep(c(alpha1(xgrid)+alpha4(xgrid)*qnorm(tau[k])),mcreps-dd),mcreps-dd,length(xgrid),byrow=T)
  Alph2Err<-A2-matrix(rep(c(alpha2(xgrid)+alpha4(xgrid)*qnorm(tau[k])),mcreps-dd),mcreps-dd,length(xgrid),byrow=T)
  Alph3Err<-A3-matrix(rep(c(alpha3(xgrid)+alpha4(xgrid)*qnorm(tau[k])),mcreps-dd),mcreps-dd,length(xgrid),byrow=T)
  
  Alph1ErrV<-(rowSums(Alph1Err^2)/length(xgrid))/A1nrm
  Alph2ErrV<-(rowSums(Alph2Err^2)/length(xgrid))/A2nrm
  Alph3ErrV<-(rowSums(Alph3Err^2)/length(xgrid))/A3nrm
  
  ErrMat<-matrix(NA,10,5)
  ErrMat[1,]<-round(c(quantile(B1bias,p=c(.25,.5),na.rm = TRUE),mean(B1bias,na.rm = TRUE),quantile(B1bias,p=c(.75),na.rm = TRUE),sqrt(var(B1bias,na.rm = TRUE))),3)
  ErrMat[2,]<-round(c(quantile(B1Error,p=c(.25,.5),na.rm = TRUE),mean(B1Error,na.rm = TRUE),quantile(B1Error,p=c(.75),na.rm = TRUE),sqrt(var(B1Error,na.rm = TRUE))),3)
  ErrMat[3,]<-round(c(quantile(B2bias,p=c(.25,.5),na.rm = TRUE),mean(B2bias,na.rm = TRUE),quantile(B2bias,p=c(.75),na.rm = TRUE),sqrt(var(B2bias,na.rm = TRUE))),3)
  ErrMat[4,]<-round(c(quantile(B2Error,p=c(.25,.5),na.rm = TRUE),mean(B2Error,na.rm = TRUE),quantile(B2Error,p=c(.75),na.rm = TRUE),sqrt(var(B2Error,na.rm = TRUE))),3)
  ErrMat[5,]<-round(c(quantile(mCerror,p=c(.25,.5),na.rm = TRUE),mean(mCerror,na.rm = TRUE),quantile(mCerror,p=c(.75),na.rm = TRUE),sqrt(var(mCerror,na.rm = TRUE))),3)
  ErrMat[6,]<-round(c(quantile(mCerror_TH,p=c(.25,.5),na.rm = TRUE),mean(mCerror_TH,na.rm = TRUE),quantile(mCerror_TH,p=c(.75),na.rm = TRUE),sqrt(var(mCerror_TH,na.rm = TRUE))),3)
  ErrMat[7,]<-round(c(quantile(ErKm/T,p=c(.25,.5),na.rm = TRUE),mean(ErKm/T,na.rm = TRUE),quantile(ErKm/T,p=c(.75),na.rm = TRUE),sqrt(var(ErKm/T,na.rm = TRUE))),3)
  ErrMat[8,]<-round(c(quantile(Alph1ErrV,p=c(.25,.5)),mean(Alph1ErrV),quantile(Alph1ErrV,p=c(.75)),sqrt(var(Alph1ErrV))),3)
  ErrMat[9,]<-round(c(quantile(Alph2ErrV,p=c(.25,.5)),mean(Alph2ErrV),quantile(Alph2ErrV,p=c(.75)),sqrt(var(Alph2ErrV))),3)
  ErrMat[10,]<-round(c(quantile(Alph3ErrV,p=c(.25,.5)),mean(Alph3ErrV),quantile(Alph3ErrV,p=c(.75)),sqrt(var(Alph3ErrV))),3)
  colnames(ErrMat)<-c("Q(0.25)","Q(0.5)","Avg","Q(0.75)","Std")
  print(k)
  print(Sc)
  print(ErrMat)
  print(table(KKK))
  
}



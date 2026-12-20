# Kvadratna ograda i nule zeta-funkcije

**AEGIS Ω · 20. decembar 2026. · Lokalna formalna provjera**

Za svaki dopušteni $D$ iz Alpögeove konstrukcije postavimo $L=\log b$ i $U=faL^2$. Zadržavamo potpisani ostatak $T$ i glavnu veličinu $H$ iz `New.Data`. Tvrdimo

$$
\boxed{mT\le 995U},\qquad
\frac{\max(mT,0)}{45faL^4}\le\frac{995}{45L^2}<1 .
\tag{1}
$$

Usporedba vrijedi za isti izbor svih nivoa, mjesta i težina. Za $T<0$ ne daje ogradu za $|T|$. Dokaz koristi jednu familiju slika i jedan racionalni faktor za dva računa. Lokalni gubitak djeljivosti i cijenu indeksa procjenjujemo odvojeno.

**Porijeklo.** Geometrijska i analitička osnova je dokaz Leventa Alpögea u čitljivom izdanju Anthropic, `lsernau/grh-lean`, revizija `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0. Ovdje koristimo bezuslovne leme iz te konstrukcije. Poziv na završne teoreme o nulama nije potreban. Pišemo $x_1=e^y$, $a=xb$, $f=|\Phi|$, $\sqrt x\le m\le 2\sqrt x$. Slova $k,\rho$ označavaju rangove polaznog i ciljnog hermitskog prostora. Simbol $N$ označava dimenziju prostora ciljnih formi, $X$ dimenziju punog prostora polaznih formi i $\ell_*$ prosti nivo `D.N`. Detaljne definicije težina, $T$ i $H$ su u [odjeljku o podacima](../AEGIS1912/PAPER.md).

### Dvije različite lokalne cijene

Na malom prostom $p<x_1$ s $\chi_d(p)\ne1$ označimo s $e_p$ broj $m$ ako je $p\equiv\pm1\bmod m$, a inače 1. Neka su $g_p$ izvorna dobit djeljivosti i $\Lambda_p$ označena mjesta. Za indeks je dovoljna težina

$$
i_p=\frac{15fa}{p}.
$$

Zaista, iz Alpögeovog računa za označeni operator uzimamo $\sum_{v\in\Lambda_p} h_v\le af$, $|\Lambda_p|\le f$ i $c_p=\lceil2mfa/p\rceil$, gdje su $h_v$ eksponenti skaliranja Heckeovih operatora. Prije uvođenja bilo kakvog većeg zajedničkog gubitka imamo

$$
m\sum_{v\in\Lambda_p}
\left(\frac{12h_v}{mp}+\frac{c_p}{m^2 f}\right)
\le \frac{14fa}{p}+\frac1m\le\frac{15fa}{p}.
$$

Na $\ell_*$ uzimamo $i_{\ell_*}=mfb$, a na ostalim prostim brojevima 0. Ocjene `marked_colength_tight` i `thin_colength` daju za isti lokalni podmodul eksponent indeksa do $Xi_p$ i potrebnu djeljivost. Iz $y^6\le L$, $y\ge1000$, $\log\ell_*\le30mL$ i $m^2\le4x$ slijedi, na svakom konačnom skupu prostih brojeva,

$$
\sum_p i_p\log p
\le 15fa\,y(1+y)+30m^2fbL\le121faL=:I.
\tag{2}
$$

Za djeljivost uzimamo zasebno $u_p=2fL(a/p)e_p$ na malim prostim brojevima, $u_{\ell_*}=2mfb$, inače 0. Ključni korak `thin_divisibilityBound` zadržava za svaki $j<m$ i skup mjesta $S$ donju ogradu eksponenta

$$
\frac{g_p}{m}-\operatorname{collisionSum}_p(S)
 +v_p(\pi)\,|\Phi_a\cap S|\,\frac{a}{x_1}
 -\frac{fL}{m}\frac ap .
$$

Oznaka $v_p(\pi)$ ovdje predstavlja tačno `piPrimeValuation P.d p`. Greška posljednjeg člana sadrži jedan $L$. Prenos s označenih mjesta koristi `IsMarked.transfer_thin` i `thin_restricted`. Za zbir grupišemo po $c$ koji za $p\equiv\pm1$ ispunjava $p=mc\pm1$, za preostale male proste po $c=p$, a za nivo po $c=1$. Za izuzetne klase $m\le2p/c$. Četiri mogućnosti po $c$ i harmonijski zbir daju `thinBudget_sum` i `thinBudget_le`

$$
\sum_p u_p\log p\le16faL\,y(1+y)\le U .
\tag{3}
$$

### Jedan racionalni faktor u obje primjene

Neka je $D_0=\sum_{p<x_1,\,\chi_d(p)\ne1}g_p\log p$, uz sumiranje samo po prostim brojevima. Definišemo `squareFactor` i `squarePoincare` pomoću

$$
c_B=\prod_{p\in\mathcal P\cup\{\ell_*\}}p^{-\lfloor g_p-u_p\rfloor},
\qquad F_s(v)=c_Bc_{\rm ss}^{-1}|G|e_0s\,\mathcal P_{\rm Poinc}(v).
$$

Ovdje je $\mathcal P$ skup malih prostih brojeva iz prethodnog odjeljka, $G$ grupa odabranih translacija, $e_0$ centralna projekcija, a $c_{\rm ss}$ nenulta konstanta identiteta za dva lanca. Zaokruživanje košta najviše $b$, pa (3) daje $\log c_B\le-D_0+U+b$. Na konačnim mjestima tačan $p$-adski modul tog istog racionalnog broja daje `indexLe_many_square`. Za konačan skup translacija $J$ i svaku familiju slika integralnih ramificiranih formi pod $F_s$, $s\in J$, cijena indeksa je najviše $|J|XI$.

Za kratke slike `span_isSquareShort_ramifiedSourceForms_eq_top` daje generatore polaznog ramificiranog prostora u granici $e^U$ za kvadrate normi. Identitet `two_mul_sum_gain_mul_log` daje

$$
2D_0=m\sum_{\tau\in\Phi_a}S(a,\tau)+mk\sum_{\tau\in\Phi}S(\kappa(\tau),\tau).
$$

Zato se drugi glavni član iz ocjene lanca, $m|\Phi_a|S_0+mk\sum_\tau J(\kappa(\tau))$, tačno piše $H-mT+2D_0$. Poslije `weylNormSq_compositeLift_square`, projekcije i skaliranja, logaritam kvadrata norme svake takve slike u trivijalnom lancu, za svako kompleksno ulaganje, zadovoljava

$$
H-mT+2D_0+U+U+x^{99}+2\log c_B
\le H-mT+4U+x^{99}+2b\le H-mT+5U .
\tag{4}
$$

Ovo je `square_span`. Poništio se $2D_0$. Član $-mT$ ostao je u procjeni.

### Koliko je translacija potrebno

Za puni izvor vrijedi `isSpread_goodPoincare` s $\eta=3/(16b^2)$. Ako je $F$ već razapeti potprostor cilja, oduzmimo fiksni dio kodimenzije i pišimo $Q(F)=N-\dim F-2\eta N$, $u=X/(2N)$. Definicija rasprostranjenosti daje izbor preslikavanja $B_s$ s

$$
\dim B_s^{-1}F\le X\left(\frac12+\frac{\dim F}{2N}+\eta\right).
$$

Dimenzijska formula daje $Q(F+\operatorname{im}B_s)\le(1-u)Q(F)$. Kada je $Q\le0$, stajemo. Inače gornju ogradu možemo zamijeniti sa $e^{-u}Q$. Primjena početne procjene pri $F=0$ daje $0<u\le 11/10$ za $\eta\le1/32$. Poslije najviše $\lfloor 2L/u\rfloor$ koraka imamo $|J|X\le4LN$ i $Q\le (10/3)N/b^2$, jer je $e^{11/10}\le10/3$. To je `IsSpread.affine_cover`.

Ograničenje na ramificirani izvor košta najviše $|J|X/b^8\le N/(4b^2)$ dimenzija. Nenulti faktori ne mijenjaju prostor slika. Pošto je $3/8+10/3+1/4<4$, slijedi `square_cover`. Iz (4) tada se mogu izabrati nezavisne slike $w_1,\ldots,w_n$ tako da

$$
(1-4/b^2)N\le n\le N,\quad
\delta\le4LNI,\quad c\le n(H-mT+5U).
\tag{5}
$$

Ovdje su $\delta$ i $c$ gornje ograde u `IndexLe` i `CovolumeLe`. U drugoj se koristi Gramova determinanta istih slika. Posebno, $n>0$.

### Donja ocjena iz determinantnog lanca

Stavimo $G_0=U/(mk)$. `exists_square_family` bira jednu familiju twistova koja radi za sva podizanja. Za svako $j$ može se uzeti funkcija nazivnika $\gamma_j$ s $\sum_{\ell\in E}\gamma_j(\ell)\le G_0$ za svaki konačan skup prostih brojeva $E$. U tom koraku se zajedno sabiraju procjene za lokalni defekt, greške twista i nazivnika te dvije konačne grupe. `AegisSquareFamilyV1` izvodi novu granicu iz tih pet procjena.

Pišimo $A_0=fmbL^2$ i $\Delta$ za `directionAmount`. Po formulama za determinantu kompresije i recipročnu vrijednost Heckeovog proizvoda, dvije cijene po dimenziji jednog podizanja su najviše

$$
3A_0+\rho G_0,\qquad
10mx_1+k(6G_0-\Delta).
$$

Prva ograda koristi arhimedsku procjenu na trivijalnoj determinanti i lokalne nazivnike na twistu. Druga čuva $-\Delta$ u svakoj glavnoj dvojci. Budući da je $3mA_0\le12U$, $10m^2x_1\le U$ i $\rho\le2k$, zbir je najviše $k(21G_0-\Delta)$. Kada se spoji $m$ podizanja, $mk\Delta=H$. Trošak promjene volumena i dopune nezavisne familije do baze pokriven je sa $2b\le U$ po dimenziji. Iz nejednakosti za kovolumen i dvostruku cijenu indeksa na uvrnutim rešetkama dobijamo `square_long`

$$
N(H-22U)\le c+2\delta .
\tag{6}
$$

### Uklanjanje nepoznatog ranga

U (6) za istu familiju uvrstimo (5). Iz (2) imamo $2\delta\le 8LNI=968NU$. Slijedi

$$
n(mT)+(N-n)(H+5U)\le(22+5+968)NU=995NU .
\tag{7}
$$

Kako je $H\ge x^4fa\ge995U$, drugi član slijeva iznosi najmanje $(N-n)995U$. Poslije oduzimanja ostaje $n(mT)\le995nU$. Podijelimo sa $n>0$. Tako se izbjegava dodatni faktor $N/n$. Iz $L\ge1000$ slijedi i strogo poređenje iz (1).

### Isti signal na dvije skale

Za $A=|\Phi_a|$, $B=|\Phi_b|$ vrijedi $0<A\le BL$, $f=A\varphi(q)$. Tačno prebrojavanje vlakana u `totalRemainder_eq` daje

$$
T=a\{B[R_q(x)-R_q(e^y)]+A R_1(e^y)\}.
$$

Uvrštavanjem u (1), dijeljenjem sa $a$ i množenjem sa $x/(mB)$, uz $x/m\le\sqrt x$, za $xR_q(e^y)\le1$ i $-xR_1(e^y)\le1$ dobijamo

$$
xR_q(x)\le995\varphi(q)L^3\sqrt x+1+L .
\tag{8}
$$

Za fiksne dopuštene parametre i $0<\varepsilon<1/100$, za svaki dovoljno velik cijeli $x$ postoji $D$ s $y\ge x^{\varepsilon/6}-1$ i $x^\varepsilon\le L\le x^\varepsilon+1$. Bezuslovna procjena na drugoj skali daje oba tražena uslova. `square_scale_witnesses` dokazuje (8) i omjer iz (1) do $995/(45x^{2\varepsilon})$ za **svaki** takav izbor $D$. Iz (8) za $q=18480$ i $\beta\ge 1/2+3\varepsilon$ slijedi

$$
xR_q(x)\le (7960\varphi(q)+3)x^\beta.
\tag{9}
$$

U `quadratic_samples` biramo $\varepsilon=\min((\beta-1/2)/3,1/200)$ za $1/2<\beta<1$ i $x=r^4+1$. Upravo su to ulazi za diskretni volumen pri $r^4$. Analitički nastavak koristi `rh_of_samples`.

**Doseg poboljšanja.** Omjer (1) poredi gornje ograde pri istom $D$. Vanjski međukorak u `MainInequality` ima red $faL^4$, a njegova zaokružena verzija $faL^5$. Na nivou (9), promjenom pomoćnog eksponenta u staroj procjeni već se može postići isti eksponent uz drugu konstantu i drugi prag. Ne tvrdimo prvenstvo ili optimalnost. Usporedba s vanjskim završnim ocjenama nije korak dokaza.

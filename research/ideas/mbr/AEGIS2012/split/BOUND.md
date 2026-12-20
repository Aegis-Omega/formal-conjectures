# Dvije dimenzije za isti aritmetički podatak

## 1. Koji izraz ograničavamo

Neka je $P$ fiksiran dopustiv parametar iz `New.Parameters`, $d=P.d$ i $q=P.q_0$.
Stavimo $\nu=1/\varphi(q)$ i $\lambda(n)=\mathbf1_{n\equiv1\bmod q}
\Lambda(n)(1-\chi_d(n))$, gdje je $\chi_d$ Legendreov simbol.
U [izvornom izrazu](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean)
$G_{d,q}$ je `logDerivMean`. Uz $g=\Re G_{d,q}(1)$ imamo za $x>0$

$$
R_{d,q}(x)=\sum_{1\le n\le x}\lambda(n)(1/n-1/x)-\nu\log x-g.
$$

[Ocjena za realne argumente](proof/AegisSplitBoundV1.lean) glasi

$$
\forall P\quad\forall C>\frac{13}{3}\sqrt{22}\quad
\exists X_0(P,C)\quad\forall x\in\mathbb R,\ x\ge X_0(P,C)\quad
x R_{d,q}(x)\le \sqrt{x}\exp\!\left(C\sqrt{\log x\log\log x}\right).
$$

Možemo uzeti $C=21$. Izraz na lijevoj strani zadržava predznak.
Ne dokazujemo dvostranu grešku, optimalnu konstantu ni prag nezavisan od $P$.

## 2. Zašto razdvajanje radi

Stavimo $y=\log x$, $\ell=\log(20736y)$, $S=\sqrt{(22y+44)\ell}$,
$w=(S+\ell)/3$ i $W=e^w$. Ranije je ista dimenzija morala platiti
i veliki modul i tanki skup mjesta. [Novi uslovi](proof/AegisSplitScaleV1.lean)
odvajaju te uloge. Oba izbora imaju isti $W$.

**Prosti brojevi.** Za fiksne $q,d$ imamo $w/y\to0$ i $w^2/y\to\infty$.
Zato $j=\lceil w\rceil$ zadovoljava $99qd\,y\le jw$ i $j\le2w$ kad je $y$
dovoljno velik. [Izbor](proof/AegisSplitPrimeV1.lean) zadovoljava svih sedam
uslova potrebnih za proste brojeve, uključujući $100(6w+1)\le y$.
Upravo $j\le2w$ dopušta [postojeći prozor](../../AEGIS1912/extensions/AegisWidePrimesV1.lean).
Zavisnost od $q,d$ prešla je u prag.

**Mjesta.** Za najmanju potenciju dvojke $m\ge\sqrt{x}$ neka $2^s=m^{22}$.
Tada je $11y\le s\log2\le11y+22$, jer $m\le2e^{y/2}$.
Za [drugu dimenziju](proof/AegisSplitPlacesV1.lean) uzmimo $n=\lceil S/\ell\rceil$.
Imamo $n\ell\le S+\ell$ i $nS\ge22y+44$.
Za $V=(5184y)^n$ vrijedi $V\le 2^s$. Uzmimo dijadni $H$ s

$$
H^n V\le2^s<(2H)^n V.
$$

Odavde $H^2\le e^S$. Dalje, $\ell_0(s)\le81s\le2592y$, pa
$(2\ell_0(s)H)^n\le2^s$. Lema `New.Parameters.exists_large_isSparse`
iz Alpögeove konstrukcije daje skup $T$ odgovarajuće klase s
$|T|\ge H^n/(nH^2)$. Uvrštavanjem i korištenjem $n\le2^n$ dobivamo

$$
\frac{3\ell_0(s)2^s}{|T|}
\le 3\ell_0(s)n2^n VH^2
\le e^\ell e^{S+\ell}e^S
=W^6.
$$

To je izravna kontrola omjera za stvarna mjesta. U tom računu nema $qd$.
[Spajanje](proof/AegisSplitAssemblyV1.lean) čuva jedan podatak $D$.
Pri istim $m,r,s$ koriste se težine iz upravo dobivenog skupa.
Zadržani su najmanja potencija trojke $r\ge x^5$, $X_1=\lfloor e^W\rfloor$,
najmanji višekratnik $b$ od $q_1X_1$ strogo iznad $\exp(W^6)$ i obje granice

$$
W-1\le\log X_1\le W,\qquad W^6\le L=\log b\le W^6+1.
$$

**Odvojena kontrola.** Za svaku raniju dopustivu skalu $V_0$
s istom dimenzijom za oba zadatka [dokazano je](proof/AegisSplitGapV1.lean)
$65000w<\log V_0$. Naime, iz prethodne [donje ograde](../../AEGIS1912/extensions/AegisScaleV1.lean)
slijedi $\sqrt{99qd\, y\log(5184y)}\le\log V_0$.
Vrijedi $q\ge18480$, $d\ge9239$, $99qd>130000^2$ i
$w\le2\sqrt{y\log(5184y)}$ za $y\ge100$.
Za isti $W$ odvojeni uslovi zato mogu važiti i kad je zajednički uslov
nemoguć za svaki indeks. Faktor 65.000 poredi logaritme pomoćnih skala.
Iz njega ne slijedi isto ubrzanje računanja ili isti pad aritmetičke greške.

## 3. Odakle dolazi broj 13

[Već provjerena potpisana procjena](../dense/BOUND.md) koristi
$mT_D\le275fa L^{7/6}$, gdje je $T_D$ ukupni ostatak podatka $D$.
Geometrija, poredbeni operatori i dio analize potiču iz
[Alpögeove metode u izdanju Anthropica](../../AEGIS1912/upstream/ATTRIBUTION.md).
Za $A=|D.aPlaces|$, $B=|D.bPlaces|$ i $\phi=\varphi(q)$ daje

$$
m\{B[R_{d,q}(x)-R_{d,q}(X_1)]+A R_{d,1}(X_1)\}
\le 275 A\phi L^{7/6}.
$$

Iz [uniformne ocjene repa](../../AEGIS1912/extensions/AegisUniformTailV1.lean)
dobivamo $xR_{d,q}(X_1)\le1$ i $-xR_{d,1}(X_1)\le1$.
[Primjena](proof/AegisSplitIntegerV1.lean) koristi baš ove predznake,
$A/B\le W^6\le L$ i $m\ge\sqrt x$. Stoga

$$
xR_{d,q}(x)\le275\phi L^{13/6}\sqrt{x}+1+L.
$$

Uz $W\ge1$ je $L^{13/6}\le(W^6+1)^2(W+1)\le W^{13}+7W^{12}$,
a $1+L\le3W^{12}\sqrt{x}$. Za svako $c>275\phi$
[zaokruživanje](proof/AegisSplitPriceV1.lean) stoga daje
$xR_{d,q}(x)\le c\,e^{13w}\sqrt{x}$ za sve dovoljno velike cijele $x$.

## 4. Od cijelih argumenata do iskaza

Neka je $P_*(x)=e^{13w(\log x)}$. Na $[\lfloor x\rfloor,\lfloor x\rfloor+1]$
[interpolacija](proof/AegisSplitRealV1.lean) daje gornju ogradu
$aP_*(x+1)\sqrt x+\nu/(4x)$ za svako $a>275\phi$, eventualno.
Kako je $P_*(x+1)/P_*(x)\to1$, izbor $275\phi<a<b<c$ upija i promjenu
argumenta i član $\nu/(4x)$. Tako ista ocjena s $c$ vrijedi za realne $x$.
[Granična vrijednost](proof/AegisSplitLimitV1.lean) je

$$
\frac{13w(y)}{\sqrt{y\log y}}\longrightarrow\frac{13\sqrt{22}}3.
$$

Granica pripada funkciji na desnoj strani. Svaki strogo veći $C$
upija i konstantu $c$. Zato je $xR_{d,q}(x)\le x^\beta$ eventualno za svako
$\beta>1/2$. Specijaliziramo $q=18480$, $d$ prost i $d\equiv9239\pmod q$.
Za $t=k^4$ raniji [identitet](../../AegisObstructionV1.lean) daje

$$
0<\mathrm{volume}(t)-( (t+1)R_{d,q}(t+1)+g-\nu\gamma )<\nu.
$$

Za $t\ge1$ možemo koristiti $(t+1)^\beta\le2^\beta t^\beta$.
Konstanta $2^\beta+|g-\nu\gamma|+\nu$ pokriva potrebnu gornju ogradu
na izabranom lijevom kraju svakog dovoljno velikog prozora.
[Završni modul](proof/AegisSplitRiemannV1.lean) time daje `split_samples`.
[Most](../../AegisMeshV1.lean) koristi taj ulaz, mogućnost izbora kvadratnog
uvrtanja bez nule na zadanom području, argument za Dirichletov red i refleksiju.
Precizne iskaze korištenih lema daju izvorne datoteke i ispis tipova.
Razdvajanje skala ne rješava zasebne obaveze za Weilove prozore ili ASTRA Type II.

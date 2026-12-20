# Diskretna ograda na četvrtim potencijama

**AEGIS Ω · Aritmetičko poređenje i nule Riemannove zeta-funkcije**

**Tvrdnja.** Ako je $s\in\mathbb C$ nula Riemannove zeta-funkcije, $s\ne1$ i $s\ne-2(n+1)$ za svaki prirodni $n$ uključujući nulu, tada je $\Re s=1/2$.

**Odakle dolazi aritmetika.** Za geometriju koristimo bezuslovne rezultate Leventa Alpögea u čitljivom izdanju Anthropic. Iz tog izvora koristimo i postojanje pomoćnih podataka, ocjenu na većem pragu i izbor jednog kvadratnog karaktera na ograničenoj traci. U nastavku pišemo argument s tim rezultatima kao citiranim teoremima. Njihovi dokazi obuhvaćeni su zavisnostima formalizacije. Ovdje ne preuzimamo zaključak o RH ili GRH. Dokaz se u značajnoj mjeri oslanja na Alpögeovu konstrukciju.

**Gdje se račun mijenja.** Prvo mjerimo obje strane na istoj nezavisnoj familiji. Puna dimenzija $N$ i iskorištena dimenzija $n$ ostaju različite do zadnjeg koraka. Time izbjegavamo odvojenu procjenu gubitka ranga. Potom svaki čvor $x=r^4+1$ određuje centrirani volumen $V_{r^4}$. Gornja ograda i donja granica zakrivljenosti prenose rezultat na sve cijele brojeve. Na kraju tačan teleskopski član u jedinici omogućava argument s negativnim dijelom Dirichletovog reda.

**Kontrola predznaka.** U cijelom argumentu koristi se jednostrana ocjena istog ponderisanog zbira. Vrijednost $T$ u prvom dijelu može biti negativna. Ni pojedinačni ostaci ni korelacije između odabranih mjesta ne moraju svi imati isti predznak. Ispuštanje osnovne gustoće mijenja upravo stepen rasta koji je važan za ovaj dokaz. Taj slučaj je obrađen na kraju.

## Konačno geometrijsko poređenje

Za svaki dopušteni skup podataka $D$ izvest ćemo jednostranu ocjenu

$$
\boxed{\displaystyle mT\le (44L+20\log 3)U\le 45faL^4},
\qquad L=\log b,\quad U=faL^3,
\tag{1}
$$

gdje je $T$ zbir ostataka po određenim beskonačnim mjestima. Ideja je izabrati nezavisne slike kratkih formi i na **istoj familiji** uporediti dvije ocjene Gramove determinante. Zadržat ćemo i član koji odgovara dimenzijama izvan njihovog raspona. On omogućava da u (1) izbjegnemo faktor jednak omjeru pune i ostvarene dimenzije.

Geometrijski ulazi su teoremi A(a), A(b), B i C Leventa Alpögea u čitljivom izdanju Anthropic. U nastavku ih koristimo kao leme. Izvod obuhvata njihovu primjenu, račun s rangom i prijelaz na aritmetički uzorak. Nema pretpostavke o položaju nula.

### Podaci i dvije veličine koje upoređujemo

Neka je $q$ pozitivan višekratnik broja $18480$, a $d$ prost broj takav da je $d\equiv q/2-1\pmod q$. Fiksirajmo jedan $D$ tipa `New.Data` za te parametre. Koristimo njegovu punu dopuštenost, uključujući uslove za nivoe i izbor mjesta. Izdvojimo veličine koje se pojavljuju u računu.

Dva praga su $x$ i $x_1=e^y$, a dugi red je $a=xb$. Brojevi $x,x_1,b$ su pozitivni cijeli brojevi. Broj podizanja u lancu je $m$. Rang ciljnog hermitskog prostora označimo sa $\rho$, a polaznog sa $k=\rho+1-m$. Vrijedi

$$
\begin{gathered}
L\ge40,\qquad L^{100}\le x,\qquad x^{10^6}\le x_1,\qquad x_1^{10^6}\le b,\\
\sqrt x\le m\le2\sqrt x,\qquad x^5\le\rho\le3x^5 .
\end{gathered}
$$

Beskonačna mjesta polja $F=\mathbb Q(\sqrt{-d},\zeta_{q_1})$ čine grupu $\Phi\simeq(\mathbb Z/q_1\mathbb Z)^\times$. Ovdje je $q_1=q\,3^{\lfloor\log_3 s\rfloor+5}2^s$ za eksponent $s$ određen sa $2^s=m^{22}$. Neka je $\Phi_a$ skup svih mjesta klase $1\bmod q$, a $\Phi_b$ odabrani podskup klase $-1\bmod q$. Pišimo

$$
A=|\Phi_a|=q_1/q,\qquad B=|\Phi_b|,\qquad
f=|\Phi|=A\varphi(q),\qquad 0<A\le BL .
$$

Prve jednakosti slijede prebrojavanjem vlakana redukcije modulo $q$, jer $q_1$ i $q$ imaju iste proste djelioce. Posljednja nejednakost je uslov na odabir $\Phi_b$ i daje $B>0$. Težina $\kappa(\tau)$ jednaka je $a/x=b$ na $\Phi_b$, a $a/x_1$ drugdje. To su cijeli brojevi jer $q_1x_1\mid b$.

Za $h\in\{1,q\}$ koristimo iste težine i konstante kao u drugom dijelu. Pišimo

$$
\begin{aligned}
\lambda_h(j)&=\mathbf 1_{j\equiv1\bmod h}\Lambda(j)
 \left(1-\left(\frac jd\right)\right),\qquad
c_h=\Re G_h(1),\\
R_h(z)&=\sum_{1\le j\le z}\lambda_h(j)(1/j-1/z)
 -\frac{\log z}{\varphi(h)}-c_h .
\end{aligned}
$$

Ovdje je $G_h$ funkcija `New.logDerivMean` za isti $d$ i modul $h$. Neka je $[-j]$ klasa od $-j$ u $\Phi$ ako je $(j,q_1)=1$, a inače jedinični element. Za $u_+=\max(u,0)$ postavimo

$$
\begin{aligned}
S(v,\tau)&=\sum_{j=1}^{a}\lambda_1(j)
       \big(v/j-\kappa([-j]\tau)\big)_+,\\
S_0&=a\left(\log a-\frac1f\sum_{\tau\in\Phi}\log\kappa(\tau)+c_1\right),\\
T&=\sum_{\tau\in\Phi_a}\big(S(a,\tau)-S_0\big),\\
H&=mk\sum_{\tau\in\Phi}
       \big(J(\kappa(\tau))-S(\kappa(\tau),\tau)\big).
\end{aligned}
$$

Tako su $T$ i $H$ redom `totalRemainder` i `mainAmount`. U $T$ je red uvijek $a$, a u $H$ zavisi od mjesta. Izraz $J(v)=\log(v!)+v\log(M/\Omega)$ koristi proizvod $M$ dvaju prostih brojeva glavnog nivoa i konstantu

$$
\Omega=\frac{2\pi}{\operatorname{rd}(F)}
 \exp\left(\gamma-\Re\frac{L'(1,\chi_d)}{L(1,\chi_d)}\right)
$$

iz `New.Parameters.bigOmega`. Ovdje je $\operatorname{rd}(F)$ korijenski diskriminant, $\chi_d$ Legendreov karakter i $\gamma$ Eulerova konstanta. Označimo $\mathcal E=UL=faL^4$.

Trebat će nam $H\ge44\mathcal E$. Za $v=\kappa(\tau)\le a$ imamo $J(v)\ge20vL$ jer su $M\ge b^{20}$ i $0<\Omega\le1$ (`log_M_div_bigOmega_mem_Icc`). U $S(v,\tau)$ mogu doprinijeti samo $j\le x_1$ jer je svaka težina barem $a/x_1$. Iz $\lambda_1(j)\le2\Lambda(j)$ i $\sum_{j\le x_1}\Lambda(j)/j\le2\log x_1$ slijedi $S(v,\tau)\le4v\log x_1\le vL$. Stoga svaka razlika u $H$ iznosi barem $\kappa(\tau)L$, pa već mjesta iz $\Phi_b$ daju

$$
H\ge mkbBL\ge mkbA\ge x^4fa\ge44\mathcal E .
\tag{2}
$$

Za treću nejednakost dovoljno je $k\ge x^5/2$ i $m\ge2\varphi(q)$. Prva slijedi iz granica za $\rho,m$, a druga iz $m\ge\sqrt x\ge L^{50}$ i uslova $\log L\ge10^{12}\varphi(q)$ na razmjere podataka. Posljednja nejednakost slijedi iz $x\ge L^{100}$ i $L\ge40$. To je račun iza `le_mainAmount` i `main_dominates`.

### Izbor nezavisnih slika

Neka je $V$ prostor ramificiranih polaznih formi, a $W$ prostor ciljnih formi na $Y_0$ u slici centralnog idempotenta $e_0$. Pišimo $p=\dim_{\mathbb C}V$ i $N=\dim_{\mathbb C}W$. Ovdje je $N$ dimenzija `targetDim`, $\rho$ je rang hermitskog prostora, a prosti nivo `D.N` označit ćemo sa $\ell_*$.

Grupa $G$ je proizvod grupa $\mathrm{GL}_{\rho}(\mathbb F_w)$ po odabranim mjestima iznad dva prosta djelioca $M$. Za $g\in G$ koristimo normalizirano Poincaréovo preslikavanje

$$
F_g\colon V\longrightarrow W,\qquad
F_g(v)=c_B c_{\rm ss}^{-1}|G|\,e_0\,g\,\mathcal P(v).
$$

Tu je $\mathcal P$ Poincaréovo preslikavanje, $c_{\rm ss}$ nenulta konstanta iz identiteta za dva lanca podizanja, a $c_B$ pozitivni racionalni faktor `invGainFactor` kojim se uzima u obzir djeljivost. Svi ulazi koriste upravo ovaj $F_g$ (`normalizedPoincare`). Uklanjanje skalara sačuvalo bi slike kao potprostore, ali bi moglo promijeniti norme i indeks.

Neka je $\Theta_1$ lanac od $m$ podizanja za trivijalni twist. Za automorfizam $\sigma$ polja $\mathbb C$ oznaka $\|\Theta_1 w\|_\sigma^2$ znači da prvo primijenimo $\sigma$ na koordinate, pa izračunamo kvadrat norme pomoću racionalne pozitivno definitne Gramove matrice.

**Teorem A(a)** daje skup $\mathcal S$ koji razapinje $V$. Njegovi elementi su integralni na svakom konačnom mjestu i zadovoljavaju

$$
\|\Theta_1F_g(v)\|_\sigma^2\le e^P,\qquad
P=H-mT+\mathcal E
\quad(g\in G,\ \sigma\in\operatorname{Aut}(\mathbb C)).
\tag{3}
$$

Predznak ispred $mT$ može se pratiti u dokazu A(a). Neka je $D_0=\sum_\ell g_\ell\log\ell$, gdje je $g_\ell$ traženi eksponent djeljivosti, a suma ide po prostim $\ell<x_1$ za koje je $\chi_d(\ell)\ne1$. Grupiranje članova po stepenima prostih brojeva daje prvi red ispod (`two_mul_sum_gain_mul_log`). Drugi slijedi uvrštavanjem definicija $H,T$.

$$
\begin{aligned}
2D_0&=m\sum_{\tau\in\Phi_a}S(a,\tau)
      +mk\sum_{\tau\in\Phi}S(\kappa(\tau),\tau),\\
mAS_0+mk\sum_{\tau\in\Phi}J(\kappa(\tau))
     &=H-mT+2D_0 .
\end{aligned}
$$

Polazne forme kojima se razapinje $V$ imaju vrijednosti čiji su kvadrati normi nakon svakog $\sigma$ najviše $e^U$. Ocjena složenog podizanja dodaje eksponent iz drugog reda i još $U$, a projekcija s translacijom najviše $x^{99}$. Kako je $c_B$ racionalan, za svaki $\sigma$ preostaje isti dodatak $2\log c_B\le-2D_0+2U+2b$. Ukupni eksponent je najviše

$$
H-mT+x^{99}+4U+2b\le H-mT+\mathcal E.
$$

Time se poništava $2D_0$, a član $-mT$ ostaje. Zadnja ocjena slijedi iz $x^{99}\le b$, $b\le U$ i $L\ge40$.

**Teorem B** daje $N>0$ i jedan konačan skup $I\subseteq G$ za koji istovremeno vrijedi

$$
w=|I|p\le5N\log(1+2b^2),\qquad
n=\dim_{\mathbb C}\left(\sum_{g\in I}\operatorname{im}F_g\right)
\ge\tau_0=(1-4/b^2)N .
\tag{4}
$$

Prag u (4) uključuje dva gubitka. Neka je $p_0$ dimenzija svih polaznih formi. U dokazu B ocjena drugog momenta i izbor translacija s parametrom $\eta=(8b^2)^{-1}$ daju za cijeli polazni prostor gubitak najviše $16\eta N=2N/b^2$ i

$$
|I|p_0\le\tfrac52(1+\log(1/(16\eta)))N
\le5N\log(1+2b^2).
$$

Ograničenje na $V$ može po translaciji oduzeti najviše $p_0-p\le p_0 f/(\ell_*-1)\le p_0 b^{-8}$ dimenzija. Zajedno se tako gubi još najviše $5Nb^{-8}\log(1+2b^2)\le2N/b^2$. Zato isti $I$ zadovoljava obje ocjene u (4).

Pošto je $4/b^2\le1/2$, imamo $0<\tau_0\le n\le N$. Iz linearnosti slijedi

$$
\operatorname{span}_{\mathbb C}\bigcup_{g\in I}F_g(\mathcal S)
=\sum_{g\in I}F_g(\operatorname{span}_{\mathbb C}\mathcal S)
=\sum_{g\in I}\operatorname{im}F_g .
$$

Iz unije s lijeve strane odaberimo bazu tog potprostora. Dobivamo tačno $n$ nezavisnih vektora $u_j=F_{g_j}(v_j)$ s $g_j\in I$, $v_j\in\mathcal S$. Izbor iz same unije čuva (3) za svaki $u_j$. Proizvoljne linearne kombinacije mogle bi izgubiti tu ocjenu.

### Indeks i Gramova determinanta iste familije

**Teorem A(b)** primjenjuje se zato što je svaki $v_j$ integralan i sve translacije pripadaju skupu $I$ iz (4). Logaritamski indeks familije $u$ u ciljnoj rešetki ograničen je sa

$$
\delta=|I|p\,(2U)=2wU .
\tag{5}
$$

Precizno, postoje $e_\ell\ge0$ takvi da za svaki konačan skup prostih brojeva $J_0$ vrijedi $\sum_{\ell\in J_0}e_\ell\log\ell\le\delta$. Za svaki izomorfizam $\iota\colon\mathbb C\simeq\overline{\mathbb Q_\ell}$ postoji matrica $C_\iota$ reda $n$ nad prstenom vrednovanja s $|\det C_\iota|_\iota\ge\ell^{-e_\ell}$. Svaka forma iz $C_\iota u$ ima integralno podizanje $\Theta_\xi$ za svaki dopušteni twist $\xi$, tj. kada je norma njegovog modula uzajamno prosta sa $\ell$. Jedna matrica služi za sve takve $\xi$.

Za jednu translaciju lokalna ocjena djeljivosti daje gubitak vrednovanja najviše $p_0\,\mathrm{err}_\ell$, gdje je $\sum_{\ell\in J_0}\mathrm{err}_\ell\log\ell\le U$. Kako je $p\ge(1-b^{-8})p_0\ge p_0/2$, logaritamska ograda po translaciji je $p_0U\le2pU$. Grupiranjem vektora po $g_j$ i uzimanjem blok dijagonalnih matrica te se ograde sabiraju i daju (5).

Za svaki $\sigma$ neka je $G_\sigma(u)$ Gramova matrica koordinatnih vektora $\sigma(\Theta_1u_j)$. Identitet `normSqAt_targetLattice` poistovjećuje njenu dijagonalu s kvadratima normi iz (3). Hadamardova nejednakost daje

$$
|\det G_\sigma(u)|\le\prod_{j=1}^n\|\Theta_1u_j\|_\sigma^2
\le e^{nP}.
$$

Dakle, u uslovu `CovolumeLe` smijemo uzeti $c=nP$. Ovdje se ograničava sama Gramova determinanta, pa se eksponent $nP$ ne dijeli sa dva.

**Teorem C** za nezavisnu familiju dužine $n\ge\tau_0$ s navedenim ogradama $c,\delta$ daje

$$
N(H-3\mathcal E)\le c+2\delta .
\tag{6}
$$

Uloga praga iz (4) vidi se u dokazu ovog ulaza. Familija se dopuni do baze sa $N-n$ pomoćnih formi. Ocjena determinante za dopunjenu bazu, dobijena formulom proizvoda, glasi

$$
0\le c+2\delta+(N-n)(2x_1^2b^2+b)+N(b+\mathcal E-H).
$$

Faktor $2$ uz indeks potiče od primjene matrica za $\iota$ i za $\bar\iota(z)=\iota(\bar z)$ na dvije strane hermitskog sparivanja. Član $N(b+\mathcal E-H)$ dolazi iz ocjene visine omjera determinanti za trivijalni twist i twist odabran za svako $\iota$. Svaka pomoćna forma dodaje najviše $2x_1^2b^2$ za kvadrat norme u logaritamskoj skali i $b$ za nazivnike. Po (4) cijena dopune iznosi najviše $4N(2x_1^2+b^{-1})\le Nb$. Kako je $b\le\mathcal E$, dva člana $Nb$ zajedno s $N\mathcal E$ daju $3N\mathcal E$ u (6). Za ovu primjenu teorema C bitan je dokazani prag za $n$.

### Račun bez gubitka zbog manjeg ranga

Uvrstimo $c=n(H-mT+\mathcal E)$ i (5) u (6). Preuređivanjem dobijamo

$$
\begin{aligned}
N(H-3\mathcal E)&\le n(H-mT+\mathcal E)+4wU,\\
n\,mT+(N-n)(H+\mathcal E)&\le4N\mathcal E+4wU.
\end{aligned}
$$

Budući da je $b=e^L\ge1$, imamo $\log(1+2b^2)\le2L+\log3$. Prva ocjena u (4) sada daje

$$
\begin{aligned}
4N\mathcal E+4wU
 &\le N\{4LU+20(2L+\log3)U\}=NK,\\
K&=(44L+20\log3)U .
\end{aligned}
$$

Iz $\log3\le2$ i $L\ge40$ slijedi $K\le45\mathcal E$. Po (2) je $K\le H+\mathcal E$. Zato jača ocjena

$$
\boxed{\displaystyle n\,mT+(N-n)(H+\mathcal E)\le NK}
$$

daje $n\,mT\le NK-(N-n)K=nK$. Dijeljenjem sa $n>0$ slijedi (1), uključujući slučaj $n=N$. Nigdje nismo zadali znak $T$ niti znak njegovih pojedinačnih sabiraka.

### Kako iz zbira po mjestima nastaju dva praga

Za $0<z\le a$ postavimo $Q_h(z)=R_h(z)+\log z/\varphi(h)+c_h$. Tada

$$
\sum_{j=1}^a\lambda_h(j)(a/j-a/z)_+=aQ_h(z).
$$

Za fiksni $j$ posmatrajmo $\tau\in\Phi_a$. Kada je $j\equiv1\bmod q$, množenje sa $[-j]$ bijektivno preslikava $\Phi_a$ na cijelu klasu $-1\bmod q$, pa tačno $B$ slika pripada skupu $\Phi_b$. Inače tamo nema nijedne slike. Ovo vrijedi i kada $(j,q_1)>1$, jer je tada $[-j]=1$ i $j\not\equiv1\bmod q$.

Prvo za svih $A$ mjesta uzmimo težinu $a/x_1$. Za $j\equiv1\bmod q$ zamijenimo je u tačno $B$ članova težinom $a/x$. Zamjenom redoslijeda u konačnoj sumi slijedi

$$
\sum_{\tau\in\Phi_a}S(a,\tau)
=a\{A Q_1(x_1)+B[Q_q(x)-Q_q(x_1)]\}.
$$

S druge strane, $\sum_{\tau\in\Phi}\log\kappa(\tau)=f(\log a-y)-B(\log x-y)$. Zbog $f=A\varphi(q)$ imamo

$$
A S_0=a\left\{A(y+c_1)+B\frac{\log x-y}{\varphi(q)}\right\}.
$$

U razlici $Q_q(x)-Q_q(x_1)$ već se poništio $c_q$. Oduzimanjem $AS_0$ poništavaju se i svi preostali glavni članovi. Preostaje identitet `totalRemainder_eq`

$$
T=a\{B[R_q(x)-R_q(e^y)]+A R_1(e^y)\}.
$$

Uvrštavanjem u (1) i dijeljenjem sa $a>0$ slijedi tražena aritmetička ocjena

$$
\boxed{\displaystyle
m\{B[R_q(x)-R_q(e^y)]+A R_1(e^y)\}
\le45 A\varphi(q)L^4 .}
\tag{7}
$$

### Čvor za analitički nastavak dokaza

Sada uzmimo $q=18480$, prost $d\equiv9239\bmod q$ i fiksno $0<\varepsilon<1/100$. Ova klasa daje $q\mid2(d+1)$ i $q\nmid d+1$, upravo uslov na parametre. Po `New.eventually_exists_data` za svaki dovoljno velik cijeli $x$ postoji jedan dopušteni $D$ s tim prvim pragom i s

$$
y\ge x^{\varepsilon/6}-1,\qquad x^\varepsilon\le L\le x^\varepsilon+1 .
$$

Za svaki dovoljno velik prirodan $r$ odaberimo takve podatke pri $x=r^4+1$. Njihovi $y,A,B,m,L$ zadovoljavaju (7), $0<A\le BL$, $B>0$ i $m\ge\sqrt x$. Time su ispunjeni svi uslovi `Paid` za $x=t+1$ sa $t=r^4\in[r^4,(r+1)^4]$. To je ulaz `SparsePrice` za račun u drugom dijelu. Oba ostatka na drugom pragu imaju isti argument $e^y$ i suprotne predznake u (7).

### Izvori i opseg

Teoremi A i B su `span_short_integralRamified_eq_top`, `indexLe_normalizedPoincare` i `enough_forms` u `New/Reduction/ShortAndEnough.lean`. Račun sa $D_0$ je u `New/UpperBound/Size/ArchimedeanSize.lean`. Teorem C je `integral_forms_long` u `New/Determinant/Twist/LongForms.lean`. U direktoriju `New/Reduction/` nalaze se definicije i normalizacije u `Data/`, `PrimeSums.lean`, `IntegralTargetForms.lean` i `Lattices/TwistedLattice.lean`. Izbor baze prati Alpögeovu konstrukciju. Ovdje se poređenje izvodi direktno iz navedenih ulaza.

Konstante provjeravamo u portu za Lean 4.33.1. Izvor je `lsernau/grh-lean`, revizija `72fead102f663d5c7a407964a13dc0cf9d977207`, podstablo `grh/src/`. Atribucija izdanja nalazi se u `upstream/NOTICE`. Lokalni račun odgovara datotekama `AegisFrameV1`, `AegisPriceV1`, `AegisComparisonV1` i `AegisPlacesV1`. Zapisi provjere daju tačne verzije i opseg provjerenih deklaracija.

## Analitički dokaz od konačnog poređenja do uslova o nulama

Izvedimo analitičku implikaciju koju koriste `rh_of_sparse` i `AegisOmega.riemannHypothesis`. Početni ulaz je lokalno konačno poređenje `fourth_power_cost`. Treba isključiti nule zete s realnim dijelom većim od $1/2$ i potom primijeniti funkcionalnu jednačinu. Za prvi korak dovoljna je gornja granica diskretnog volumena na rijetkim čvorovima.

### Težine i centriranje

Neka je $q=18480$, a $d$ prost broj u klasi $9239\bmod q$. Tada je $d\equiv7\bmod 8$ i $(q,d)=1$. Za isti $d$ koristimo i modul $1$. U definicijama za oba modula pišemo $\nu=1/\varphi(q)$, $\chi_d(n)=\left(\frac{n}{d}\right)$ i

$$
\lambda(n)=\mathbf 1_{n\equiv1\bmod q}\Lambda(n)(1-\chi_d(n)).
$$

Ovdje je $\Lambda$ von Mangoldtova funkcija. Za neglavni Dirichletov karakter $\psi$ pišemo $E_\psi(s)=L(s,\psi)$, a za glavni uzimamo cijelo produženje $(s-1)L(s,\psi)$. Kvadratni twist $\psi\chi_d$ je karakter modulo $qd$. Stavimo

$$
\begin{aligned}
G(s)&=\nu\left[\sum_{\psi\bmod q}
\left(\frac{E'_{\psi\chi_d}}{E_{\psi\chi_d}}-
\frac{E'_\psi}{E_\psi}\right)(s)-1\right],\\
c_q&=\Re G(1),\qquad \kappa=c_q+\nu(1-\gamma),
\end{aligned}
$$

gdje je $\gamma$ Eulerova konstanta. Ostatak koji ulazi u konačno poređenje glasi

$$
R_q(x)=\sum_{1\le j\le x}\lambda(j)(1/j-1/x)-\nu\log x-c_q .
$$

To su definicije `New.lambdaKResidueClass`, `New.entireL`, `New.quadTwist`, `New.logDerivMean`, `New.primeRemainder` i lokalna `offset`. U nastavku su vanjske deklaracije bez posebne oznake iz prostora `New` Alpögeova dokaza u izdanju Anthropic. Lokalne deklaracije su iz `AegisOmega.Discrete` i `AegisOmega.Discrete.Lift`.

### Diskretni nagib i volumen

Uzmimo ponovo $q=18480$. Neka je $a_n=\lambda(n)-\nu$ za $n\ge1$, $a_0=0$, $P_n=\sum_{j=1}^n a_j$, $H_n=\sum_{j=1}^n1/j$. Definirajmo

$$
u_0=0,\qquad u_n=\sum_{j=1}^n a_j/j-\kappa\quad(n\ge1),
\qquad V_n=\sum_{i=1}^n u_i.
$$

Zamjenom redoslijeda u konačnoj sumi dobivamo

$$
V_n=(n+1)\sum_{j=1}^n a_j/j-P_n-n\kappa,
\qquad P_n=(n+1)u_n+\kappa-V_n\quad(n\ge1).
$$

U $R_q(n+1)$ težina zadnjeg člana je nula. Uvrštavanje prethodne formule daje tačnu normalizaciju

$$
V_n=(n+1)R_q(n+1)+c_q-\nu\gamma+
\nu(n+1)(\gamma-H_n+\log(n+1)).
$$

Zadnji sabirak je u $(0,\nu)$ jer $H_n-\log(n+1)<\gamma<H_{n+1}-\log(n+1)$ (`Real.eulerMascheroniSeq_lt_eulerMascheroniConstant`, `Real.eulerMascheroniConstant_lt_eulerMascheroniSeq'` iz Mathliba). Time su dokazane lokalne `normalize` i `node_interval`. Promjena $\kappa$ za konstantu $\delta$ promijenila bi $V_n$ za $-n\delta$.

### Šta konačno poređenje daje na mreži

Indeks $r$ odsad označava broj intervala mreže. Geometrijski rang $\rho$ iz prethodnog dijela više ne koristimo. Fiksirajmo $1/2<\beta<1$ i $\varepsilon=\min((\beta-1/2)/5,1/200)$. Za svaki dovoljno velik $r$ biramo podatke na $x=r^4+1$ po `eventually_exists_data`. Pišemo $y=\log x_1$, $L=\log b$, $A=\#\Phi_a$, $B=\#\Phi_b$. Za iste podatke vrijedi

$$
y\ge x^{\varepsilon/6}-1,\quad 0\le L\le x^\varepsilon+1,\quad
m\ge\sqrt x,\quad 0\le A\le BL,\quad B>0.
$$

Ovdje su $A,B$ brojevi mjesta iz `Data.aPlaces` i `Data.bPlaces`. Po `Data.m_sq_mem_Icc` vrijedi $m^2\ge x$. Po `Data.card_aPlaces` i `Data.towerDeg_le_card_bPlaces_mul` imamo $0<A\le BL$, pa je $B>0$.

Lokalna `fourth_power_cost` daje $m\,\mathrm{totalRemainder}\le45\,\mathrm{errorUnit}\,L$. Koristi konačne ulaze `Data.enough_forms`, `Data.span_short_integralRamified_eq_top`, `Data.indexLe_normalizedPoincare`, `TwistedLattice.covolumeLe_of_normSqAt_le`, `Data.integral_forms_long` i `Data.le_mainAmount` uz granice veličina podataka. Iz `Data.errorUnit` i `Data.f_eq_card_aPlaces_mul` imamo $\mathrm{errorUnit}=A\varphi(q)\,(D.a)\,L^3$. Uvrštavanjem `Data.totalRemainder_eq` i dijeljenjem pozitivnim parametrom $D.a$ slijedi

$$
m\{B[R_q(x)-R_q(e^y)]+A R_1(e^y)\}\le45A\varphi(q)L^4 .
$$

Bezuslovna `eventually_abs_primeRemainder_le` daje $|R_j(e^y)|\le y^{-K}$ za $j=q,1$ i dovoljno velik $y$, za svaki fiksni prirodni $K$. Za fiksirane $d,\beta,\varepsilon$ prvo odaberimo prirodni $K>12/\varepsilon$. Za taj $K$ uzmimo veći od dvaju pragova za $y$ koji odgovaraju modulima $q$ i $1$. Za svaki dovoljno velik $x$ i svaki $y\ge x^{\varepsilon/6}-1$ tada vrijedi $y\ge x^{\varepsilon/12}$ i $y^K\ge x$. Zato su $x|R_j(e^y)|\le 1$ za oba modula. Konstanta i početak mreže smiju zavisiti od $d,\beta$, ali ne i od indeksa čvora ili daljnjeg izbora $D$. Koristimo samo $xR_q(e^y)\le1$ i $-xR_1(e^y)\le1$. Množenjem sa $x/(mB)$ dobivamo

$$
xR_q(x)\le45\varphi(q)L^5\sqrt x+1+L
\le(1440\varphi(q)+3)x^\beta,
$$

jer $L\le2x^\varepsilon$ i $1/2+5\varepsilon\le\beta$. Za $t=r^4\ge1$ imamo $x=t+1\le2t$, pa normalizacija daje $V_t\le Ct^\beta$ sa $C=(1440\varphi(q)+3)2^\beta+|c_q-\nu\gamma|+\nu$. Ova primjena `node_of_balance` i `samples_of_nodes` čuva znak ukupnog ostatka. Za `samples_of_sparse` dovoljan je jedan takav $t$ u svakom dovoljno kasnom intervalu $[r^4,(r+1)^4]$.

### Popunjavanje mreže četvrtih stepena

Po `lambdaKResidueClass_nonneg` vrijedi $a_i\ge-\nu$. Za $n\ge1$ razlika $V_t-V_n-(t-n)u_n$ jednaka je

$$
\begin{cases}
\displaystyle\sum_{n<i\le t} a_i((t+1)/i-1), &t\ge n,\\
\displaystyle\sum_{t<i\le n} a_i(1-(t+1)/i), &t<n .
\end{cases}
$$

Desna težina je najveća pri $i=n+1$, a lijeva pri $i=n$. Obje su nenegativne i najviše $|t-n|/n$. Pošto ima $|t-n|$ članova, razlika je barem $-\nu(t-n)^2/n$. Za $r=\lfloor n^{1/4}\rfloor$ uzmimo uzorak iz intervala s indeksom $r+1$ ako je $u_n\ge0$, odnosno $r-1$ inače. Za dovoljno velik $n$ oba postoje. Tada $(t-n)u_n\ge0$, $t\le81n$ i $|t-n|\le8(r+2)^3\le216n^{3/4}$. Prema tome

$$
V_n\le C\,81^\beta n^\beta+\nu\,216^2 n^{1/2}\le(C\,81^\beta+\nu\,216^2)n^\beta.
$$

Lokalne `tangent` i `cap_of_corners` daju upravo ovu jednostranu granicu.

### Dirichletova transformacija i korekcija u jedinici

Pišimo $D_h(s)=\sum_{n\ge1}h_n n^{-s}$. Iz $0\le\lambda(n)\le2\Lambda(n)$ i $\sum_{j\le n}\Lambda(j)/j\le2\log n$ (`lambdaKResidueClass_le_two_mul_vonMangoldt`, `sum_vonMangoldt_div_le`) uz Mathlibovu `ArithmeticFunction.vonMangoldt_le_log` i $H_n\le1+\log n$ slijedi $a_n,u_n=O(1+\log n)=O(n^{1/4})$, pa $P_n,V_n=O(n^{5/4})$. Definirajmo

$$
e_n(s)=n^{-s}-(n+1)^{-s}-s n^{-s-1},
\qquad T_h(s)=\sum_{n\ge1}h_n e_n(s).
$$

Za $\Re s\ge1/2$, $|s|\le M$ vrijedi $e_n(s)=s\int_n^{n+1}(t^{-s-1}-n^{-s-1})\,dt$. Derivacija funkcije $t^{-s-1}$ ima modul najviše $(M+1)n^{-5/2}$ na tom intervalu, odakle $|e_n(s)|\le M(M+1)n^{-5/2}$. Stoga su $T_P,T_V$ holomorfne za $\Re s>1/2$ po lokalno uniformnoj majoranti $O(n^{-5/4})$.

Za $\Re s>4$ apsolutna konvergencija dopušta sumaciju po dijelovima. Iz $D_a(s)=sD_P(s+1)+T_P(s)$, $D_u(s)=sD_V(s+1)+T_V(s)$ i formule za $P_n$ slijedi

$$
\begin{aligned}
D_a(s)&=s(s-1)D_V(s+1)+C(s),\\
C(s)&=s[T_V(s)+D_u(s+1)+\kappa\zeta(s+1)]+T_P(s).
\end{aligned}
$$

I $D_u(s+1)$ i $\zeta(s+1)$ tu imaju apsolutno konvergentne redove već za $\Re s>1/2$. Stoga je korekcija $C$ holomorfna za $\Re s>1/2$. Pri $s=1$ njen $n$-ti član je

$$
(V_n+P_n)e_n(1)+(u_n+\kappa)/n^2
=\kappa/n-\kappa/(n+1),
$$

pa je $C(1)=\kappa$ teleskopiranjem (`tilt`, `correction_one`).

Kineski teorem o ostacima daje cijeli broj $j\equiv1\bmod q$ takav da je $\chi_d(j)=-1$, jer je $d$ neparan i $(d,q)=1$. Stoga nijedan $\psi\chi_d$ nije glavni karakter. U izrazu za $D_\lambda$ samo glavni karakter bez twista doprinosi polom $\nu/(s-1)$. Zbog dodatnog $-1$ unutar definicije $G$ treba vratiti još $\nu$. Precizno, po `LSeries_lambdaKResidueClass_eq_add_logDerivMean` ortogonalnost karaktera daje $D_\lambda(s)=\nu s/(s-1)+G(s)$ za $\Re s>1$. Stavimo $\zeta_0(s)=\zeta(s)-1/(s-1)$ uz $\zeta_0(1)=\gamma$ (`differentiable_riemannZeta₀` i `riemannZeta₀_one` u Mathlibu). Iz $D_a=D_\lambda-\nu\zeta$ dobijamo

$$
N(s)=G(s)+\nu(1-\zeta_0(s))-C(s)
=s(s-1)D_V(s+1)\qquad(\Re s>4).
$$

Lijeva strana je meromorfna za $\Re s>1/2$ po `analyticAt_entireL`, holomorfna pri $\Re s\ge1$ po `analyticAt_logDerivMean_of_one_le_re`, a `ofReal_re_logDerivMean_one` daje $G(1)=c_q$. Zato $N(1)=0$.

### Izbor twista, reziduum i Landauov argument

Za testnu tačku $\rho$ s $1/2<\Re\rho<1$ odaberimo $1/2<\beta<\Re\rho$. Bezuslovna `exists_entireL_quadTwist_ne_zero` iz `Lib.Analytic.QuadraticTwist` daje jedan prost $d$ u zadanoj invertibilnoj klasi takav da za sve $\psi$ vrijedi $E_{\psi\chi_d}(w)\ne0$ kad $\Re w\ge\beta$, $|\Im w|\le|\Im\rho|$. Za taj $d$ primijenimo prethodne ocjene. Ovo područje uključuje i cijeli potrebni dio realne ose. Svaka cijela $E_\psi$ je nenulta u $1$ i zato nije identički nula. U okolini $w$ pišemo $E_\psi(s)=(s-w)^m h(s)$ s $h(w)\ne 0$, pa je $E_\psi^\prime/E_\psi=m/(s-w)+h^\prime/h$. Dakle $N$ ima najviše prost pol. Izostanak nula twistova isključuje pozitivne doprinose reziduu. U ovom području `tendsto_sub_mul_logDerivMean` daje

$$
\lim_{s\to w}(s-w)N(s)=-\nu\sum_{\psi\bmod q}\operatorname{ord}_w E_\psi\le0.
$$

Ako je taj limes i nenegativan, zbir nenegativnih redova iščezava. Svaki red mora biti nula. Tada $E_\psi(w)\ne0$ po `analyticOrderNatAt_entireL_eq_zero_iff`, pa je $N$ regularna u $w$.

Pišimo $V=f-g$ sa $f_n=\max(V_n,0)$ i $g_n=\max(-V_n,0)$. Za apscise apsolutne konvergencije imamo $\sigma_f\le1+\beta$, $\sigma_g\le9/4$. Ako je $\sigma_g=1+c>1+\beta$, na povezanoj poluravni $\Re s>c$ po jedinstvenosti meromorfnog nastavka vrijedi

$$
N(s)=s(s-1)\big[D_f(s+1)-D_g(s+1)\big].
$$

Lokalna `germ` daje jednakost na probušenim okolinama, a neprekidnost u regularnim tačkama daje jednakost vrijednosti. Ako je $c<1$, uzmimo dovoljno malu probušenu okolinu $c$ bez drugih polova. Na njenom realnom dijelu $c<t<1$ identitet s redovima daje realnu vrijednost $N(t)$. Kada $t\downarrow c$, slijedi

$$
(t-c)N(t)\ge(t-c)t(t-1)D_f(t+1)\longrightarrow0,
$$

jer je $t(t-1)<0$, $D_g(t+1)\ge0$ i $D_f$ je regularna pri $1+c$. Realna tačka $c$ leži u odabranom području bez nula twistova. Reziduum je zato i nenegativan i nepozitivan, pa je $N$ regularna pri $c$. Za $c\ge1$ regularnost već znamo. Funkcija

$$
D_f(z)-\frac{1}{z-1}\frac{N(z-1)-N(1)}{(z-1)-1}
$$

holomorfno produžava $D_g$ preko $1+c$. Pri $c=1$ podijeljena razlika ima vrijednost $N'(1)$. Ovdje je ključna jednakost $N(1)=0$.

Takvo produženje $F$ u disku poluprečnika $r$ oko $\alpha=\sigma_g$ je nemoguće. Oduzmimo proizvoljnu konačnu podsumu $S$ reda $D_g$. U $x=\alpha+r/4$ imamo $(-1)^k(F-S)^{(k)}(x)\ge0$ za svaki $k$ po deriviranju preostalog reda (`LSeries.iteratedDeriv_alternating`, Mathlib). Disk oko $x$ poluprečnika $3r/4$ sadržan je u početnom disku i obuhvata $y=\alpha-r/4$. Taylorov red funkcije $F-S$ oko $x$ zato u $y$ konvergira i ima nenegativne članove. Slijedi $S(y)\le F(y)$. Sve konačne podsume su ograničene i $D_g(y)$ apsolutno konvergira, protivno $y<\alpha$. To dokazuje lokalne `landau` i `negative_part`.

### Testna tačka i refleksija

Sada je $\sigma_g\le1+\beta$, pa isti meromorfni identitet vrijedi za $\Re s>\beta$. Desna strana je holomorfna pri $\rho$, reziduum je nula i svi $E_\psi(\rho)$ su nenulti. Za glavni karakter to isključuje $\zeta(\rho)=0$ jer je $E_1(\rho)=(\rho-1)\zeta(\rho)\prod_{p\mid q}(1-p^{-\rho})$. Ovdje koristimo Mathlibovu `DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta`. Granica $\rho=1$ isključena je u samom iskazu. Klasična zeta tamo ima pol, a Mathlib koristi posebno definiranu vrijednost. Za ostale $\Re\rho\ge1$ dovoljan je Mathlibov `riemannZeta_ne_zero_of_one_le_re`.

Ako bi netrivijalna nula $s\ne1$ imala $\Re s<1/2$, onda $s\ne0$ jer $\zeta(0)=-1/2$. Isključeni su i negativni parni brojevi. Zato je $\Gamma_{\mathbb R}(s)$ konačna i nenulta, pa bi dovršena zeta iščezavala u $s$ i po funkcionalnoj jednačini u $1-s$. To daje nulu zete desno od $1/2$, što je već isključeno. Ovaj korak koristi Mathlibove `riemannZeta_zero`, `Complex.Gammaℝ_eq_zero_iff`, `riemannZeta_def_of_ne_zero` i `completedRiemannZeta_one_sub`. Preostaje $\Re s=1/2$, što je zaključak lokalne `rh_of_samples` preko `zero_exclusion`.


## Granice i negativne kontrole

Za signal $\lambda$ promijenimo centriranje u $a_j=\lambda(j)+b$ s $b\ge0$ na $j\ge1$. Tu spadaju izostavljanje gustoće i pogrešan znak $b=\nu$. Označimo taj volumen s proizvoljnim novim linearnim pomakom $k$ sa $W_n$. Iz formule za volumen, bez ikakve procjene svakog sabirka, slijedi

$$
W_n-V_n=(\nu+b)\big((n+1)H_n-n\big)+(\kappa-k)n .
$$

Po bezuslovnom $R_q(x)\to0$ i tačnoj normalizaciji iz drugog dijela imamo $V_n=o(n)$. Stoga je $W_n/n\to+\infty$ za svaki fiksni $k$. To isključuje ogradu $W_n\le C n^\beta$ za $\beta<1$ čak i na podnizu koji teži beskonačnosti. Ovo je sadržaj kontrola `shift_flow` i `wrong_sign`.

Ako ostavimo ispravnu težinu, ali od $V_n$ oduzmemo $\delta n$ za fiksno $\delta>0$, rezultat je na kraju negativan. Jednostrani test prolazi već s $C=0$. Dodavanje istog člana obara svaki takav test za $\beta<1$ (`opposite_sides`). Zbog toga se $C(1)=\kappa$ mora vezati za uklanjanje singularnosti stvarne transformacije.

U ovoj ruti nema obaveze dokazivanja odvojenog znaka za svaki mješoviti član Weilove forme. Ne koriste se AEGIS-ovi konačni prozori, efektivni testovi visine, empirijsko uklapanje momenata ni ranije RH implikacije iz drugih repozitorija.

## Mapa za provjeru

- Geometrijsko poređenje odgovara lokalnim deklaracijama `frame_cost`, `comparison` i `fourth_power_cost`.
- Prijelaz na izabrane aritmetičke čvorove koriste `node_of_balance` i `samples_of_nodes`.
- Interpolaciju i jednoznačan tretman granice u jedinici koriste `tangent`, `cap_of_corners`, `tilt` i `correction_one`.
- Analitičko isključenje nula koriste `negative_part`, `no_zero_of_cap` i `zero_exclusion`.
- Glavna deklaracija je `AegisOmega.riemannHypothesis`. Definicija cilja je Mathlibova `RiemannHypothesis` iz modula `Mathlib.NumberTheory.LSeries.RiemannZeta`.


## Promjenjivi prozor i Dirichletovi karakteri

Za svaki fiksni par $q,d$ s $18480\mid q$, $q>0$ i prostim $d\equiv q/2-1\pmod q$ izvest ćemo jednu gornju ogradu koja vrijedi prije izbora eksponenta $\beta>1/2$. U ovom dodatku $Y=\log x$, a $v=\log x_1$. Stavimo

$$
\begin{aligned}
\ell&=\log(5184Y), & F&=99qd,\\
w(Y)&=\sqrt{FY\ell}+\ell, & W&=e^{w(Y)},\\
\Pi(x)&=e^{30w(\log x)}, & K_q&=1440\varphi(q)+3.
\end{aligned}
$$

Dobit ćemo za sve dovoljno velike cijele $x$ i potom za sve dovoljno velike realne $x$, redom,

$$
\begin{aligned}
xR_q(x)&\le K_q\Pi(x)\sqrt x,\\
xR_q(x)&\le K_q\Pi(x+1)\sqrt x+\frac1{4x\varphi(q)}.
\end{aligned}
$$

Faktor $\Pi$ je subpotencijski jer $w(Y)/Y\to0$. Za svaki $\delta>0$ vrijedi $\Pi(x)\le x^\delta$ od nekog praga koji smije zavisiti od $q,d,\delta$.

### Ulaz i normalizacija

Neka je $E_\psi=L(\cdot,\psi)$ za neglavni karakter, a za glavni neka je to cijelo produženje $(s-1)L(s,\psi)$. Pišimo $\chi_d(j)=\left(\frac jd\right)$ za Legendreov simbol, $\Lambda$ za von Mangoldtovu funkciju i $\nu_h=1/\varphi(h)$. Za $h\in\{1,q\}$ koristimo

$$
\begin{aligned}
G_h(s)&=\nu_h\left[\sum_{\psi\bmod h}
\left(\frac{E'_{\psi\chi_d}}{E_{\psi\chi_d}}-
\frac{E'_\psi}{E_\psi}\right)(s)-1\right],\\
c_h&=\Re G_h(1),\\
\lambda_h(j)&=\mathbf 1_{j\equiv1\bmod h}\Lambda(j)(1-\chi_d(j)),\\
R_h(t)&=\sum_{1\le j\le t}\lambda_h(j)(1/j-1/t)-\nu_h\log t-c_h .
\end{aligned}
$$

Ulaz je **četvrta potencija iz prvog dijela**, $mT\le45faL^4$. Broj podizanja ovdje označavamo sa $\mu$ da bismo $m$ sačuvali za modul karaktera. Uvrštavanjem identiteta za $T$ i $f=A_a\varphi(q)$ te dijeljenjem sa $a>0$ za jedan dopušteni skup podataka dobijamo

$$
\mu\{A_b[R_q(x)-R_q(e^v)]+A_a R_1(e^v)\}
\le45A_a\varphi(q)L^4 .
$$

Tu je $L=\log b$, $\mu\ge\sqrt x$, a $A_a,A_b$ su brojevi mjesta sa $0<A_a\le A_b L$. Dovoljno je imati ovaj ulaz za podatke koje ćemo izabrati.

### Koliko širok prozor traži konstrukcija

Za velike $Y$ imamo $1\le\ell\le Y$. Neka su $s_0=\sqrt{FY\ell}$ i $n=\lceil s_0/\ell\rceil$. Tada $n\ge2$ i

$$
n\ell\le s_0+\ell=w(Y),\qquad FY\le n w(Y).
$$

Za drugu nejednakost koristimo $s_0^2\le n\ell\,w(Y)$. Time su zadovoljena dva ključna uslova u `IsLargeScale`. Provjerimo preostale. Iz $n\le2^n$ i $7776Y\le(1296Y)^n$ slijedi

$$
7776Yn2^n\le(5184Y)^n\le W.
$$

Također $2\cdot10^6Y\le W$, $n+1\le1+w(Y)\le W$ i na kraju $100(6w(Y)+1)\le Y$. Budući da $w(Y)\to\infty$, vrijede i $w(Y)\ge10^{12}C_{q,d}$ i $W\ge2h_K+2$, gdje je $C_{q,d}$ fiksna konstanta `constantBound`, a $h_K$ broj klasa polja $\mathbb Q(\sqrt{-d})$.

Za svaki drugi dopušteni par $n',W'$ pri istom $Y$ vrijedi $n'\ell\le\log W'$ i $FY\le n'\log W'$. Otuda

$$
FY\ell\le(\log W')^2,\qquad w(Y)\le\log W'+\ell .
$$

Ova blizina optimuma do aditivnog $\ell$ odnosi se **samo na $\log W$ unutar uslova `IsLargeScale`**. Iz nje ne slijedi optimalnost ocjene za $R_q$.

### Prosti brojevi u širokim logaritamskim prozorima

Potreban je prag nezavisan od rastućeg $n$. Za fiksni pozitivan $M$ djeljiv sa $4$, za sve dovoljno velike $w$, svaki prirodni $n\le2w$ i svaki $k\ge2$ sa $Q=M^k\le W^{n+7}$, gdje je $W=e^w$, vrijedi

$$
\begin{gathered}
W\le U\le W^{n+7}\quad\Longrightarrow\quad
\exists p\ \text{prost takav da je}\\
p\equiv1\pmod Q,\qquad U\le\log p\le U+W.
\end{gathered}
$$

Stavimo $l=3w^2$ i $X=e^{w/2}$. Tada $Q,U\le e^l$, $X^2=W$ i $2l^{25}\le X$. Karakteri modulo $Q$ čiji je kvadrat glavni dolaze s fiksnog modula $M^2$. Oba modula imaju iste proste djelioce, pa se njihove regularizirane funkcije podudaraju. Za tu konačnu familiju nenultost u jedinici daje zajedničku donju granicu $1/l$ na $|s-1|\le1/l$ za velike $l$. Ovdje se za glavni karakter koristi $E_\psi(s)/s$. Bezuslovna lema `norm_logDeriv_entireL_le` sada za sve karaktere modulo $Q$ na $|s-1|\le1/X$ daje

$$
E_\psi(s)\ne0,\qquad |E'_\psi(s)/E_\psi(s)|\le2l^{25}\le X.
$$

Za $a_j=\mathbf 1_{j\equiv1\bmod Q}\Lambda(j)$ ortogonalnost daje pri $\Re z>0$

$$
D(z)=z\sum_{j\ge1}\frac{a_j}{j^{1+z}}
=\frac{1-z\sum_{\psi\bmod Q}(E'_\psi/E_\psi)(1+z)}{\varphi(Q)}.
$$

Desna strana je holomorfna na disku $|z|\le1/X$ i $|D|\le2$. Neka je $P(z)=\sum_{1\le j<e^U}a_j j^{-1-z}$. Ako nema traženog prostog broja, u prozoru doprinose samo više potencije prostih brojeva. Suma $\sum_p\sum_{j\ge2}(\log p)p^{-3j/4}$ je konačna i za velike $w$ manja od $X$.

Primijenimo Newmanovu ocjenu `norm_sub_mul_sum_term_le` na

$$
J(z)=(D(z)-zP(z))\exp\!\left(-2+Uz+\tfrac X4(1+Xz)^2\right).
$$

Na kružnici $|z|=1/X$ realni dio eksponenta je $-2+(U+t)\Re z$ za $t=X^2(1+X\Re z)/2\in[0,W]$. Za $\Re z\le1/U$ uspoređuje se konačni zbir s redom pri $1+1/U$, čija suma iznosi najviše $2U$. Za $\Re z\ge1/U$ isti red ograničava rep iza prozora, a unutar prozora služi prethodna suma viših potencija. Tako je $|J|\le3U$ na kružnici. U središtu je

$$
|J(0)|=\frac{e^{X/4-2}}{\varphi(Q)}>3U
$$

jer je $3e^{2l+2}<e^{X/4}$ za velike $w$. To proturječi principu maksimuma.

Za $M=qd$ i $w=w(Y)$ imamo $n\le w\le2w$. U konstrukciji je $\mu$ najmanja potencija dvojke koja je barem $\sqrt x$, a $2^s=\mu^{22}$ uz $s\le32Y$. Neka je $q_1=q\,3^{\lfloor\log_3s\rfloor+5}2^s$. Uslovi skale daju

$$
\mu\le q_1d\le(qd)^{2(s+6)}\le W^n .
$$

Za $b$ uzimamo najmanji višekratnik $q_1\lfloor e^W\rfloor$ veći od $\exp(W^6)$. Korak je najviše $\exp(w^2+W)\le\exp(W^6)$, pa je $L\le W^6+\log2$. Kako je $24L\le W^7$ za velike $W$, potrebni počeci prozora $U\in[L,24\mu L]$ leže u dopuštenom rasponu. Leme `exists_isAdmissibleData` i `exists_hasFields` daju za svaki dovoljno velik cijeli $x$ jedan skup podataka sa

$$
x_1=\lfloor e^W\rfloor,\qquad v\ge W-1,\qquad W^6\le L\le W^6+1.
$$

Tako $\varepsilon(x)=6w(Y)/Y$ daje $x^{\varepsilon(x)/6}=W$ i $x^{\varepsilon(x)}=W^6$. Postojanje je izvedeno za promjenjivi eksponent iz samih uslova konstrukcije. Uvrštavanje $\varepsilon(x)$ u tvrdnju koja za svaki fiksni $\varepsilon$ daje vlastiti prag ostavilo bi taj korak neopravdanim.

### Rep s rastućim eksponentom

Treba opravdati zajednički prag za $x|R_h(e^v)|\le1$. Ocjena za svaki unaprijed fiksiran stepen uz vlastiti prag ovdje sama po sebi ne bi bila dovoljna.

Fiksirajmo $h=1$ ili $q$. Stavimo $r(u)=R_h(e^u)$, $F_h(s)=G_h(s)/s$ i $\Phi(s)=(F_h(s)-F_h(1))/(s-1)$ s uklonjivom vrijednošću u jedinici. Iz ocjena za proste sume u `New` imamo da je $r$ Lipschitzova s konstantom $26$ na $[0,\infty)$ i

$$
\Phi(s)=\int_0^\infty r(u)e^{(1-s)u}\,du\qquad(\Re s>2).
$$

Za svaki dovoljno velik $l$ funkcija $F_h$ je holomorfna i $|F_h|\le l^{26}$ na $\Re s\ge1-l^{-26}$, $|s|\le e^l$. Uzmimo

$$
\begin{aligned}
B&=\lceil\log v\rceil, & l&=(2B+5)\log v,\\
k&=\lfloor v^{2B+4}\rfloor, & H&=(k+1)/v .
\end{aligned}
$$

Kako je $B\le\log v+1$, za sve dovoljno velike $v$ istovremeno vrijedi

$$
l^{52}\le v,\qquad v^{3B+7}\le e^{\sqrt v/2},\qquad
1<H,\quad 4H\le e^l=v^{2B+5}.
$$

Prve dvije ocjene slijede iz $l\le9\log^2 v$ i $(3B+7)\log v\le13\log^2 v$. Disk oko $1+H$ poluprečnika $H+l^{-26}$ leži u navedenom području. Za koeficijent $C_k=(-H)^kH\Phi^{(k)}(1+H)/k!$ Cauchyjeva ocjena na tom disku daje

$$
|C_k|\le4Hl^{52} e^{-v/(2l^{26})}\le v^{-B-1}.
$$

Zaista, na rubu je $|\Phi|\le2l^{52}$. Omjer $H/(H+l^{-26})$ je barem $1/2$, a njegova potencija reda $k+1$ najviše $e^{-v/(2l^{26})}$. S druge strane, deriviranjem pod integralom $C_k$ postaje prosjek funkcije $r$ uz gustoću gama raspodjele $H^{k+1}u^ke^{-Hu}/k!$. Sredina je $v$ i varijansa $v^2/(k+1)$. Uz $\delta=v^{-B-1}$ i $|u-v|\le\delta+(u-v)^2/\delta$ slijedi

$$
|C_k-r(v)|\le26\left(\delta+\frac{v^2}{(k+1)\delta}\right)
\le52v^{-B-1}.
$$

Dakle $|r(v)|\le v^{-B}$. Za svaki $x\ge1$ sa $\log x\le(\log v)^2$ imamo $x\le v^B$. Na našem prozoru $v\ge e^{w(Y)}-1$ povlači $\log v\ge w(Y)-1\ge\sqrt Y$. Zato jedan prag pokriva oba modula i sve dopuštene $v$.

### Cijeli i realni argumenti

Ako $A_a/A_b\le Z$, množenje početne nejednakosti sa $x/(\mu A_b)$ uz $xR_q(e^v)\le1$ i $-xR_1(e^v)\le1$ daje

$$
xR_q(x)\le45\varphi(q)ZL^4\sqrt x+1+Z .
$$

Za $Z=L\le2W^6$ dobijamo prvu najavljenu ogradu jer je $W^{30}=\Pi(x)$.

Za dvije fiksne skale $0<\eta\le\varepsilon<1/100$ rangovi i polje zavise samo od $x$ uz fiksne $q,d$. Lema `exists_isSparse_of_ranks` na manjoj skali $U=x^{\eta/6}$ daje $A_a\le A_b U^6$. Za taj izbor mjesta zatim konstruiramo težine i proste nivoe pri $W=x^{\varepsilon/6}$. Kako je $U^6\le W^6\le L$, uslov na broj mjesta ostaje ispunjen. Za $v\ge W-1$ opet vrijedi $\log x\le(\log v)^2$ od nekog praga. Tako $Z=x^\eta$ i $L\le2x^\varepsilon$ daju

$$
xR_q(x)\le(720\varphi(q)+2)x^{1/2+4\varepsilon+\eta}.
$$

Za realni prijelaz stavimo $S(t)=tR_q(t)$. Na $0<a\le t\le b$ vrijedi

$$
S(t)=\sum_{1\le j\le\lceil b\rceil}\lambda_q(j)(t/j-1)_+
-\nu_q t\log t-c_qt .
$$

Suma je konveksna, pa za $x=ua+zb$, $u,z\ge0$, $u+z=1$, iz $\log(t/x)\le t/x-1$ slijedi

$$
S(x)\le uS(a)+zS(b)+\nu_q\frac{(x-a)(b-x)}x .
$$

Naime, razlika za $t\log t$ ograničena je sa $(ua^2+zb^2-x^2)/x$. Za ogradu $Ct^\alpha$ na krajevima, $C\ge0$, $0\le\alpha\le1$, konkavnost ostavlja dodatak najviše $\nu_q(b-a)^2/(4x)$. Između $r^4+1$ i $(r+1)^4+1$ za $r\ge7$ razmak je najviše $5r^3$, pa je dodatak do $25\nu_q\sqrt x/4$. Između susjednih cijelih brojeva dodatak je do $\nu_q/(4x)$. Tu uzmemo $\alpha=1/2$ i zajednički $C=K_q\Pi(x+1)$ zbog monotonosti $\Pi$ za velike argumente. To dokazuje drugu ogradu.

### Jedan izbor za sve karaktere

Za $m\ge1$, $\beta>1/2$ i $H\ge0$ uzmimo $q=18480m$. Klasa $9240m-1$ kvadriranjem daje $1\bmod q$, a njeni prosti brojevi su $7\bmod8$. Lema `exists_entireL_quadTwist_ne_zero` daje jedan prost $d$ te klase tako da za sve $\psi\bmod q$ vrijedi

$$
E_{\psi\chi_d}(s)\ne0\qquad(\Re s\ge\beta,\ |\Im s|\le H).
$$

Za taj $d$ neka je $\nu=\nu_q$, $\gamma$ Eulerova konstanta i $\kappa=c_q+\nu(1-\gamma)$. Pišimo

$$
a_j=\lambda_q(j)-\nu,\quad
u_n=\sum_{j=1}^n a_j/j-\kappa,\quad V_n=\sum_{i=1}^n u_i .
$$

Zamjenom redoslijeda sabiranja dobijamo

$$
\begin{aligned}
V_n&=(n+1)R_q(n+1)+c_q-\nu\gamma+\theta_n,\\
\theta_n&=\nu(n+1)\left(\gamma+\log(n+1)-\sum_{j=1}^n1/j\right).
\end{aligned}
$$

Granice za harmonijske sume daju $0<\theta_n<\nu$. Uzmemo li $\delta=\beta-1/2$, cjelobrojna ocjena daje $V_n\le C n^\beta$ za velike $n$ sa $C=K_q2^\beta+|c_q-\nu\gamma|+\nu$. Stoga pozitivni dio ima apscisu apsolutne konvergencije najviše $1+\beta$.

Provjerimo zašto argument s negativnim dijelom vrijedi za cijeli pravougaonik. Za niz $h$ pišimo $D_h(s)=\sum_{n\ge1}h_n n^{-s}$ i postavimo

$$
\begin{aligned}
P_n&=\sum_{j=1}^n a_j=(n+1)u_n+\kappa-V_n,\\
T_h(s)&=\sum_{n\ge1}h_n\left(n^{-s}-(n+1)^{-s}-sn^{-s-1}\right).
\end{aligned}
$$

Iz $\lambda_q(j)\le2\Lambda(j)$ slijedi $u_n=O(\log^2(2n))$ i $P_n,V_n=O(n^{5/4})$. Na kompaktima u $\Re s>1/2$ zagrada je $O(n^{-5/2})$, pa su $T_P,T_V$ holomorfne. Za $\Re s>4$ ortogonalnost karaktera daje $D_a=G_q+\nu(s/(s-1)-\zeta(s))$. Dvije sumacije po dijelovima, za $a$ i $u$, daju

$$
\begin{aligned}
C(s)&=s[T_V(s)+D_u(s+1)+\kappa\zeta(s+1)]+T_P(s),\\
N(s)&=G_q(s)+\nu\left(\frac{s}{s-1}-\zeta(s)\right)-C(s)\\
&=s(s-1)D_V(s+1).
\end{aligned}
$$

Pri $s=1$ članovi $C$ su $\kappa/n-\kappa/(n+1)$ po formuli za $P_n$. Kako je $G_q(1)=c_q$, slijedi $N(1)=0$. Razlika $N-G_q$ holomorfna je u $\Re s>1/2$.

Neka je $V=f-g$ za $f_n=\max(V_n,0)$, $g_n=\max(-V_n,0)$. Kad bi apscisa reda $D_g$ bila $1+c>1+\beta$, meromorfni identitet s $D_V=D_f-D_g$ vrijedio bi za $\Re s>c$. Ako je $c<1$, za realne $t\downarrow c$ imamo

$$
(t-c)N(t)\ge(t-c)t(t-1)D_f(t+1)\longrightarrow0 .
$$

Reziduum pri $c$ je dakle nenegativan. Odabrani twistovi nemaju nule u $c$, pa je isti reziduum $-\nu\sum_\psi\operatorname{ord}_c E_\psi\le0$. Moguć je samo prost pol, stoga je $N$ regularna pri $c$. Za $c\ge1$ regularnost slijedi iz klasične nenultosti regulariziranih funkcija. U oba slučaja

$$
D_f(z)-\frac{N(z-1)}{(z-1)(z-2)}
$$

produžava $D_g$ holomorfno preko $1+c$, uključujući $c=1$ zbog $N(1)=0$. To proturječi Landauovom teoremu za red s nenegativnim koeficijentima. Zato oba reda konvergiraju apsolutno u $\Re z>1+\beta$.

Za svaku tačku $\Re s>\beta$, $|\Im s|\le H$ transformacija $s(s-1)\sum_{n\ge1}V_n n^{-s-1}$ je regularna. Kako se razlikuje od $G_q$ za holomorfan član, slijedi

$$
0=\operatorname{Res}_s G_q
=-\nu\sum_{\psi\bmod q}\operatorname{ord}_s E_\psi .
$$

Svi redovi su nenegativni, pa u cijelom tom području nijedan $E_\psi$ nema nulu. Izbor $d$ smije zavisiti od $m,\beta,H$.

Za karakter $\chi\bmod m$ i njegov prijenos $\psi\bmod q$ pri $s\ne1$ imamo

$$
L(s,\psi)=L(s,\chi)\prod_{p\mid q,\ p\nmid m}(1-\chi(p)p^{-s}).
$$

Nula pri modulu $m$ dala bi nulu pri $q$. Tako za sve karaktere modulo $m$ istovremeno vrijedi

$$
\Re s>\beta,\quad |\Im s|\le H,\quad s\ne1
\quad\Longrightarrow\quad L(s,\chi)\ne0.
$$

Izborom $1/2<\beta<\Re s$ i $H=|\Im s|$ isključujemo desnu polovinu otvorene kritične trake. Iz nule u lijevoj polovini funkcionalna jednačina primitivnog karaktera dala bi nulu $L(1-s,\chi^{-1})$ na desnoj strani, jer su gama faktori regularni i nenulti, a dodatni Eulerovi faktori nemaju nula pri $\Re s>0$. Dakle za sve Dirichletove karaktere, uključujući neprimitivne,

$$
0<\Re s<1,\quad L(s,\chi)=0\quad\Longrightarrow\quad\Re s=1/2 .
$$

Na granici $\Re s=0$ dodatni Eulerovi faktori mogu iščezavati. Zaključak je ograničen na Dirichletove $L$-funkcije u otvorenoj traci.

**Izvori.** Konstrukcija podataka i analitičke leme potiču iz rada Leventa Alpögea, čitljivo izdanje Anthropic, PBC, 2026, Apache 2.0, revizija `72fead102f663d5c7a407964a13dc0cf9d977207`. Prilagođeni su argumenti iz `New/Reduction/Data/Existence`, `New/Reduction/Zeros/PrimeNumberTheorem`, `Lib/Analytic/Primes` i `Lib/Analytic/PrimeNumberTheorem/Tauberian`. Izbor twista i refleksija koriste `Lib/Analytic/QuadraticTwist` i `Lib/Analytic/ZeroSymmetry`.


### Granice trake za primitivne karaktere

Za primitivan karakter $\chi$ modula $q\ne 1$ vrijedi $\chi\ne 1$ zato što trivijalan karakter ima provodnik 1. Za $q=1$ riječ je o zeti. Izuzimamo u tom slučaju $-2,-4,\ldots$ kao trivijalne nule, za preostale parne karaktere $0,-2,-4,\ldots$, a za neparne $-1,-3,\ldots$.

Neka je $s$ nula izvan odgovarajućeg skupa. Bezuslovno odsustvo nula za $\Re s\ge1$ primjenjuje se i na graničnoj pravoj. Posebnu vrijednost koju Mathlib koristi u $s=1$ za zetu isključuje lema o njenoj nenultosti. Dakle, $\Re s<1$.

Pretpostavimo $\Re s\le0$. U konvenciji Mathliba faktor $\Gamma_{\mathbb R}(s+\delta)$, s $\delta$ određenim parnošću, tada može biti nula samo u prethodno nabrojenim tačkama ili u $s=0$ za $q=1$. Posljednju mogućnost isključuje $\zeta(0)=-1/2$. Iz $L(s,\chi)=0$ slijedi da je i dovršena funkcija nula. Funkcionalna jednačina za primitivni inverzni karakter daje dovršenu nulu u $1-s$, pa i $L(1-s,\chi^{-1})=0$. Ali $\Re(1-s)\ge1$. Izuzetak $1-s=1$ za glavni karakter već smo isključili. Time preostaje otvorena traka i primjenjuje se prethodni rezultat.

Izjava i definicija trivijalnih nula u modulu `AegisPrimitiveV1` preuzete su iz `FormalConjectures/Millennium/RiemannHypothesis.lean`, redovi 74–77 i 83–86, u vlastitom imenskom prostoru. Dokaz se oslanja na modularni rezultat `dirichlet_strip` i funkcionalnu jednačinu iz Mathliba. Za neprimitivne karaktere ne prenosimo argument preko granice trake.

## Šta aritmetički rezultat mijenja na stvarnim Weilovim paketima

Ovo je primjena nakon završetka dokaza. Prvi dio o brzini repa ne koristi položaj nula na kritičnoj pravoj. Drugi dio koristi već izvedeni aritmetički rezultat tačno pri zamjeni $1-\bar\rho$ sa $\rho$. Obrnuto korištenje tog dijela kao ulaza bilo bi kružno.

### Jedan rez za potpisane blokove

Za $g\in C_c^\infty((0,\infty),\mathbb C)$ pišimo $M_g(s)=\int_0^\infty x^{s-1}g(x)\,dx$. Neka je $m_\rho$ višestrukost netrivijalne nule Riemannove zeta-funkcije. Za dva paketa $a,b$ mješovita eksplicitna formula iz AEGIS-a daje

$$
\begin{aligned}
P(a,b)&=M_a(0)\overline{M_b(1)}+M_a(1)\overline{M_b(0)}-B(a,b),\\
P(a,b)&=\sum_\rho m_\rho M_a(\rho)\overline{M_b(1-\bar\rho)}.
\end{aligned}
$$

Ovdje je $B$ aritmetička strana u konvenciji PR606. Redoslijed faktora uz drugu nulu bitan je čak i za izvod ocjene prije korištenja RH. Za konačni skup nula $S$ neka je $E_S(a,b)$ razlika između $P(a,b)$ i istog zbira po $S$.

Izbor $\varepsilon=1/2$ iz rute ASTRA C daje broj sa višestrukostima $O((n+1)^{3/2})$ po ljusci. Kubni pad daje sumabilnu majorantu $O((n+1)^{-3/2})$. Za proizvoljan red repa upotrijebimo operator $Ag=g-xg'$ i cijenu

$$
p_j(g)=2^j\int_0^\infty (1+x^{-1})|A^j g(x)|\,dx.
$$

Parcijalna integracija bez graničnog člana daje $M_{Ag}(s)=(1+s)M_g(s)$. U otvorenoj kritičnoj traci $1+|\Im s|\le 2|1+s|$, a $x^{\Re s-1}\le1+x^{-1}$. Slijedi $(1+|\Im s|)^j |M_g(s)|\le p_j(g)$. Primijenimo to u obje tačke mješovitog člana. Ako je $j+\ell=k+2$, dva stepena su na raspolaganju za sumiranje jer je $|\rho|\le1+|\Im\rho|$. Pišimo

$$
Z(T)=\sum_{|\Im\rho|>T}\frac{m_\rho}{|\rho|^2}.
$$

Postojeća sumabilnost inverznih kvadrata daje $Z(T)\to0$. Za svaki $T\ge0$ i svaki konačni $S$ koji sadrži sve nule do visine $T$, dobijamo

$$
\begin{aligned}
 &(1+T)^k\left|\sum_{i,r} u_i\overline{v_r} E_S(a_i,b_r)\right|\\
 &\quad\le Z(T)\left(\sum_i |u_i|p_j(a_i)\right)
                    \left(\sum_r |v_r|p_\ell(b_r)\right).
\end{aligned}
$$

Dakle, za $\varepsilon>0$ visinu biramo prije izbora redova, dimenzija, paketa i koeficijenata. Promjenom reda ili paketa mijenja se cijena na desnoj strani. Ovdje se apsolutne vrijednosti koriste za grešku odsijecanja. Znak glavnog mješovitog zbira do ovog mjesta ostaje u formuli. Primjena `one_cut_for_blocks` ima zasebnu provjeru zatvorenja sa 66 200 deklaracija.

### Tačna donja granica poslije uklanjanja proizvoljnih nula

Sada koristimo $1-\bar\rho=\rho$. Za $a=M_g(0)$ i $b=M_g(1)$ označimo s $W_S(g)$ budžet nakon uklanjanja skupa $S$,

$$
W_S(g)=-\Re B(g,g)-\sum_{\rho\in S}m_\rho |M_g(\rho)|^2.
$$

Slijedi $W_S(g)+2\Re(a\bar b)=\sum_{\rho\notin S}m_\rho|M_g(\rho)|^2$. Po uključenju konačnih skupova $W_S(g)$ opada, a desna strana teži nuli. Zato je za svaki realan $C$

$$
\boxed{\ \big(\forall S,\ C\le W_S(g)\big)\iff C\le-2\Re(a\bar b).\ }
$$

Nužnost koristi sve rezove. Nenegativnost na jednom rezu ne garantuje nenegativnost granice. Jedan strogo negativan rez već daje strogo negativnu granicu. Za $C=0$ dovoljno je da je $a=0$ ili $b=0$. Dopušteni su i nenulti momenti, primjerice $b=-a$.

### Kada je potrebna korekcija ranga jedan

Neka su $a_i,b_i$ dva momenta paketa $g_i$. Za proizvoljnu familiju razmatramo matricu budžeta na svakom konačnom skupu indeksa. Njena kvadratna forma na konačno podržanom $c$ je upravo $W_S(\sum_i c_ig_i)$. Ona je nenegativna za svaki $c$ i $S$ ako i samo ako su svi $a_i=0$ ili postoji isti $z\in\mathbb C$ s $\Re z\le0$ i $b_i=z a_i$ za sve $i$.

Za nužnost neka je $D=a_i b_j-a_j b_i\ne0$. Koeficijenti $b_j-a_j$ i $a_i-b_i$ daju kombinaciju čija su oba momenta $D$. Granična vrijednost je $-2|D|^2<0$, pa već neki konačni rez propada. Ako su sve determinante nula i $a_i\ne0$, uzmemo $z=b_i/a_i$ i testiramo taj pojedinačni paket. Obrat slijedi iz $2\Re(a\overline{za})=2|a|^2\Re z$.

Za proizvoljan smjer $w$ dodajmo matricu s unosima $t\overline{w_i}w_j$. Tačna provjera za sve rezove sada je

$$
2\Re\!\left(\Big(\sum_i c_i a_i\Big)\overline{\Big(\sum_j c_j b_j\Big)}\right)
  \le t\Big|\sum_i c_i w_i\Big|^2
$$

za sve konačno podržane $c$. Za $w_i=a_i+b_i$ koeficijent $1/2$ je dovoljan jer

$$
W_S(g)+\tfrac12|a+b|^2\ge\tfrac12|a-b|^2.
$$

Oštrina slijedi na stvarnom glatkom paketu iz `WeilArchimedeanPacketWitnessV1`. To je nenegativna funkcija $g$ oko 1, jednaka 1 u unutrašnjem intervalu, s nosačem u $[39/40,41/40]$. Oba momenta $a,b$ različita su od nule. Za $g(2x)$ oni su $a,b/2$. Determinanta je $-ab/2\ne0$. Prethodna dva koeficijenta daju jednake nenulte momente $D,D$. Poslije korekcije granični budžet je $(4t-2)|D|^2$. Svaki $t<1/2$ zato pada na nekom konačnom rezu, na istom paru paketa. Optimalnost se odnosi na navedenu normalizaciju smjera $a+b$.

U dodatku ASTRA C ove izjave nose imena `all_cuts_iff`, `all_cuts_line`, `priced_psd_iff` i `dyad_price` u prostoru `AEGIS.Astra.Arithmetic`. Završna primjena `above_cutoff` daje prozorsku nepozitivnost za sve $L>693/2000$ i pakete u odgovarajućem logaritamskom prozoru s oba momenta jednaka nuli. Slijedi iz `all_windows` za svaki realan $L$. Broj $693/2000$ dolazi iz ranijeg iskaza u Leanovom modulu `RHSmallWindowCanonicalJoinV1` i ovdje nema ulogu optimalnog praga. Ne koristimo ekstrapolaciju prozora pune širine $13/8$ odnosno poluširine $13/16$.

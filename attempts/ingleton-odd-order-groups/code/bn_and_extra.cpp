#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <unordered_set>
#include <unordered_map>
#include <queue>
#include <functional>
#include <string>
#include <iomanip>

using namespace std;

struct SubGroup {
    vector<uint64_t> bits;
    int order;
    int conj_class;
};

struct VecHash {
    size_t operator()(const vector<uint64_t>& v) const {
        size_t h = 1469598103934665603ULL;
        for (uint64_t x : v) h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};

struct Group {
    int n, words;
    function<int(int, int)> op_fn;
    vector<int> inv, gens_G;

    inline int op(int a, int b) const { return op_fn(a, b); }

    void init() {
        words = (n + 63) / 64;
        inv.assign(n, -1);
        for (int a = 0; a < n; ++a) {
            if (inv[a] != -1) continue;
            int cur = a; vector<int> cyc = {0};
            while (cur != 0) { cyc.push_back(cur); cur = op(cur, a); }
            int m = cyc.size(); inv[0] = 0;
            for (int i = 1; i < m; ++i) inv[cyc[i]] = cyc[m - i];
        }
        vector<uint64_t> sub(words, 0); sub[0] = 1;
        vector<int> el = {0}; gens_G.clear();
        for (int x = 1; x < n; ++x) {
            if (!(sub[x >> 6] & (1ULL << (x & 63)))) {
                gens_G.push_back(x); sub[x >> 6] |= (1ULL << (x & 63)); el.push_back(x);
                for (size_t i = 0; i < el.size(); ++i)
                    for (int g : gens_G) {
                        int v = op(el[i], g);
                        if (!(sub[v >> 6] & (1ULL << (v & 63)))) { sub[v >> 6] |= (1ULL << (v & 63)); el.push_back(v); }
                    }
            }
        }
    }

    vector<uint64_t> closure(const vector<int>& gens) const {
        vector<uint64_t> bits(words, 0); vector<int> elems;
        auto add = [&](int x) { if (!(bits[x >> 6] & (1ULL << (x & 63)))) { bits[x >> 6] |= (1ULL << (x & 63)); elems.push_back(x); } };
        add(0); for (int g : gens) add(g);
        for (size_t i = 0; i < elems.size(); ++i) for (int g : gens) add(op(elems[i], g));
        return bits;
    }

    int popcount(const vector<uint64_t>& b) const {
        int c = 0; for (uint64_t x : b) c += __builtin_popcountll(x); return c;
    }

    vector<uint64_t> conjugate(const vector<uint64_t>& b, int g) const {
        vector<uint64_t> res(words, 0); int gi = inv[g];
        for (int w = 0; w < words; ++w) {
            uint64_t m = b[w];
            while (m) {
                int x = (w << 6) | __builtin_ctzll(m);
                int y = op(op(g, x), gi);
                res[y >> 6] |= (1ULL << (y & 63));
                m &= m - 1;
            }
        }
        return res;
    }

    vector<SubGroup> enumerate_subgroups(int max_subs, bool& trunc) const {
        trunc = false;
        unordered_map<vector<uint64_t>, int, VecHash> seen;
        vector<SubGroup> subs; vector<vector<int>> rep_gens; vector<int> reps;
        auto reg = [&](const vector<uint64_t>& bits, const vector<int>& gens) {
            if (seen.count(bits)) return;
            if ((int)subs.size() >= max_subs) { trunc = true; return; }
            int cid = reps.size(), ord = popcount(bits), rid = subs.size();
            reps.push_back(rid); rep_gens.push_back(gens);
            queue<int> q; seen[bits] = rid; subs.push_back({bits, ord, cid}); q.push(rid);
            while (!q.empty()) {
                int u = q.front(); q.pop(); auto ub = subs[u].bits;
                for (int gg : gens_G) {
                    auto cb = conjugate(ub, gg);
                    if (!seen.count(cb)) {
                        int nid = subs.size(); seen[cb] = nid; subs.push_back({cb, ord, cid}); q.push(nid);
                        if ((int)subs.size() >= max_subs) { trunc = true; return; }
                    }
                }
            }
        };
        for (int g = 0; g < n; ++g) {
            vector<uint64_t> b(words, 0); int cur = 0;
            while (!(b[cur >> 6] & (1ULL << (cur & 63)))) { b[cur >> 6] |= (1ULL << (cur & 63)); cur = op(cur, g); }
            reg(b, {g}); if (trunc) break;
        }
        vector<int> cyc_gens;
        for (auto& s : subs) {
            if (s.order <= 1) continue;
            bool done = false;
            for (int w = 0; w < words && !done; ++w) {
                uint64_t m = s.bits[w];
                while (m) {
                    int x = (w << 6) | __builtin_ctzll(m);
                    if (x != 0) {
                        int cur = x, cnt = 1; while (cur != 0) { cur = op(cur, x); cnt++; }
                        if (cnt == s.order) { cyc_gens.push_back(x); done = true; break; }
                    }
                    m &= m - 1;
                }
            }
        }
        for (size_t r = 0; r < reps.size() && !trunc; ++r) {
            int id = reps[r]; if (subs[id].order == n) continue;
            auto cb = subs[id].bits; auto cg = rep_gens[r];
            for (int g : cyc_gens) {
                if (cb[g >> 6] & (1ULL << (g & 63))) continue;
                auto ng = cg; ng.push_back(g);
                auto nb = closure(ng);
                if (!seen.count(nb)) { reg(nb, ng); if (trunc) break; }
            }
        }
        return subs;
    }

    bool verify_aut(const vector<int>& phi) const {
        if ((int)phi.size() != n) return false;
        vector<bool> seen(n, false);
        for (int x : phi) { if (x < 0 || x >= n || seen[x]) return false; seen[x] = true; }
        for (int g : gens_G)
            for (int x = 0; x < n; ++x)
                if (phi[op(g, x)] != op(phi[g], phi[x])) return false;
        return true;
    }

    void scan_bn(const string& label, const vector<pair<string, vector<int>>>& extra_auts = {}) const {
        bool trunc = false;
        auto subs = enumerate_subgroups(12000, trunc);
        if (trunc) { cout << "[BN " << label << "] truncated" << endl; return; }
        int S = subs.size();

        vector<pair<string, vector<int>>> auts;
        for (auto& ap : extra_auts) {
            if (verify_aut(ap.second)) auts.push_back(ap);
            else cerr << "WARNING: invalid aut " << ap.first << " for " << label << endl;
        }
        // Inner auts (one per conjugacy class of elements)
        vector<bool> vis(n, false);
        for (int g = 1; g < n; ++g) {
            if (vis[g]) continue;
            queue<int> q; vis[g] = true; q.push(g);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (int gg : gens_G) {
                    int v = op(op(gg, u), inv[gg]);
                    if (!vis[v]) { vis[v] = true; q.push(v); }
                }
            }
            vector<int> phi(n); int gi = inv[g];
            for (int x = 0; x < n; ++x) phi[x] = op(op(g, x), gi);
            // Also check order of inner aut
            int ord = 1, cur = g;
            while (true) {
                bool is_id = true;
                for (int gg : gens_G) if (op(op(cur, gg), inv[cur]) != gg) { is_id = false; break; }
                if (is_id) break;
                cur = op(cur, g); ord++;
            }
            if (ord > 1) auts.push_back({"inn(ord=" + to_string(ord) + ")", phi});
        }

        double best_r = 0.0, best_inv_coset = 0.0;
        string best_aut;
        int bk1=-1, bk2=-1, bF=0, bFk1=0, bFk2=0, bk12=0;

        for (auto& ap : auts) {
            const auto& phi = ap.second;
            // Check if involution
            bool is_inv = true;
            for (int x = 0; x < n; ++x) if (phi[phi[x]] != x) { is_inv = false; break; }

            vector<uint64_t> Fbits(words, 0); int Fsz = 0;
            for (int x = 0; x < n; ++x) if (phi[x] == x) { Fbits[x >> 6] |= (1ULL << (x & 63)); Fsz++; }
            if (Fsz == n) continue;

            vector<pair<int, int>> inv_subs;
            for (int i = 0; i < S; ++i) {
                if (subs[i].order <= 1 || subs[i].order == n) continue;
                bool ok = true;
                for (int w = 0; w < words && ok; ++w) {
                    uint64_t m = subs[i].bits[w];
                    while (m) {
                        int x = (w << 6) | __builtin_ctzll(m);
                        int y = phi[x];
                        if (!(subs[i].bits[y >> 6] & (1ULL << (y & 63)))) { ok = false; break; }
                        m &= m - 1;
                    }
                }
                if (ok) {
                    int fk = 0;
                    for (int w = 0; w < words; ++w) fk += __builtin_popcountll(subs[i].bits[w] & Fbits[w]);
                    inv_subs.push_back({i, fk});
                }
            }

            for (size_t a = 0; a < inv_subs.size(); ++a) {
                int i1 = inv_subs[a].first, fk1 = inv_subs[a].second;
                long long o1 = subs[i1].order;
                for (size_t b = a + 1; b < inv_subs.size(); ++b) {
                    int i2 = inv_subs[b].first, fk2 = inv_subs[b].second;
                    long long o2 = subs[i2].order;
                    int o12 = 0;
                    for (int w = 0; w < words; ++w) o12 += __builtin_popcountll(subs[i1].bits[w] & subs[i2].bits[w]);
                    if (o12 == o1 || o12 == o2) continue;
                    double k1k2 = (double)o1 * o2 / (double)o12;
                    double r = (k1k2 / (double)n) * (k1k2 / (double)n) * (double)Fsz / (double)(fk1 * fk2);
                    if (r > best_r) {
                        best_r = r; best_aut = ap.first;
                        bk1 = i1; bk2 = i2; bF = Fsz; bFk1 = fk1; bFk2 = fk2; bk12 = o12;
                    }
                    if (is_inv) {
                        // Also test strong conjecture: |I1|*|I2| / (|I|*|I12|) <= 1!
                        int f12 = 0;
                        for (int w = 0; w < words; ++w) f12 += __builtin_popcountll(subs[i1].bits[w] & subs[i2].bits[w] & Fbits[w]);
                        double I1 = (double)o1 / fk1, I2 = (double)o2 / fk2;
                        double I12 = (double)o12 / f12, Itot = (double)n / Fsz;
                        double ir = (I1 * I2) / (Itot * I12);
                        if (ir > best_inv_coset) best_inv_coset = ir;
                    }
                }
            }
        }
        cout << "[BN " << label << " |H|=" << n << " (|H^2|=" << (long long)n*n << ") #subs=" << S
             << " #auts=" << auts.size() << "] max_BN=" << fixed << setprecision(5) << best_r
             << " max_I_ratio=" << best_inv_coset;
        if (bk1 != -1) {
            cout << " (" << best_aut << " K1=" << subs[bk1].order << " K2=" << subs[bk2].order
                 << " K12=" << bk12 << " F=" << bF << " FK1=" << bFk1 << " FK2=" << bFk2 << ")";
        }
        cout << (best_r > 1.0 + 1e-12 ? " !!! VIOLATOR !!!" : "") << endl;
    }
};

Group build_C(int m) { Group G; G.n = m; G.op_fn = [m](int a, int b) { return (a+b)%m; }; G.init(); return G; }
Group wreath_Cq(const Group& B, int q) {
    Group G; int bn = B.n, base_n = 1; for (int i=0;i<q;++i) base_n *= bn;
    G.n = base_n * q; auto opB = B.op_fn;
    G.op_fn = [bn, q, opB](int a, int b) {
        int t1=a%q, u1=a/q, t2=b%q, u2=b/q, v1[8], v2[8], v[8];
        for (int i=0;i<q;++i) { v1[i]=u1%bn; u1/=bn; v2[i]=u2%bn; u2/=bn; }
        for (int i=0;i<q;++i) v[i]=opB(v1[i], v2[(i+q-t1)%q]);
        int res=0; for (int i=q-1;i>=0;--i) res=res*bn+v[i]; return res*q+((t1+t2)%q);
    }; G.init(); return G;
}
Group build_U4(int p) {
    Group G; G.n = p*p*p*p*p*p;
    G.op_fn = [p](int u, int v) {
        int a[6], b[6], c[6]; for (int i=5;i>=0;--i) { a[i]=u%p; u/=p; b[i]=v%p; v/=p; }
        c[0]=(a[0]+b[0])%p; c[1]=(a[1]+b[1]+a[0]*b[3])%p; c[2]=(a[2]+b[2]+a[0]*b[4]+a[1]*b[5])%p;
        c[3]=(a[3]+b[3])%p; c[4]=(a[4]+b[4]+a[3]*b[5])%p; c[5]=(a[5]+b[5])%p;
        int res=0; for (int i=0;i<6;++i) res=res*p+c[i]; return res;
    }; G.init(); return G;
}
Group build_heis_rtimes_Ck(int p, int lam, int k, int r) {
    Group G; G.n = p*p*p*k;
    vector<int> p1(k,1), p2(k,1), p3(k,1);
    int lr=1; for (int i=0;i<r;++i) lr=(lr*lam)%p; int lr1=(lr*lam)%p;
    for (int t=1;t<k;++t) { p1[t]=(p1[t-1]*lam)%p; p2[t]=(p2[t-1]*lr)%p; p3[t]=(p3[t-1]*lr1)%p; }
    G.op_fn = [p,k,p1,p2,p3](int a, int b) {
        int t1=a%k; a/=k; int z1=a%p; a/=p; int y1=a%p; int x1=a/p;
        int t2=b%k; b/=k; int z2=b%p; b/=p; int y2=b%p; int x2=b/p;
        int ax2=(p1[t1]*x2)%p, ay2=(p2[t1]*y2)%p, az2=(p3[t1]*z2)%p;
        return ((((x1+ax2)%p)*p+((y1+ay2)%p))*p+((z1+az2+x1*ay2)%p))*k+((t1+t2)%k);
    }; G.init(); return G;
}
Group build_maxclass_3group(int r) {
    int mod=1; for (int i=0;i<r;++i) mod*=3;
    Group G; G.n = mod*mod*3;
    G.op_fn = [mod](int u, int v) {
        int t1=u%3; u/=3; int b1=u%mod; int a1=u/mod;
        int t2=v%3; v/=3; int b2=v%mod; int a2=v/mod;
        int na2=a2, nb2=b2;
        if (t1==1) { na2=(mod-b2)%mod; nb2=(a2-b2+mod)%mod; }
        else if (t1==2) { na2=(b2-a2+mod)%mod; nb2=(mod-a2)%mod; }
        return (((a1+na2)%mod)*mod+((b1+nb2)%mod))*3+((t1+t2)%3);
    }; G.init(); return G;
}
Group build_F27_rtimes_C13_C3(bool include_galois) {
    auto mul27 = [](int a, int b) {
        int av[3]={a%3,(a/3)%3,a/9}, bv[3]={b%3,(b/3)%3,b/9}, c[5]={0,0,0,0,0};
        for (int i=0;i<3;++i) for (int j=0;j<3;++j) c[i+j]=(c[i+j]+av[i]*bv[j])%3;
        c[1]=(c[1]+c[3])%3; c[0]=(c[0]+2*c[3])%3; c[2]=(c[2]+c[4])%3; c[1]=(c[1]+2*c[4])%3;
        return c[0]+3*c[1]+9*c[2];
    };
    auto add27 = [](int a, int b) { return ((a%3+b%3)%3)+3*(((a/3)%3+(b/3)%3)%3)+9*((a/9+b/9)%3); };
    int gen13=1; for (int x=2;x<27;++x) { int cur=x, ord=1; while (cur!=1){cur=mul27(cur,x);ord++;} if (ord==13){gen13=x;break;} }
    vector<int> p13(13,1); for (int i=1;i<13;++i) p13[i]=mul27(p13[i-1],gen13);
    vector<int> frob(27); for (int x=0;x<27;++x) frob[x]=mul27(mul27(x,x),x);
    int q = include_galois ? 3 : 1;
    Group G; G.n = 27*13*q;
    G.op_fn = [mul27,add27,p13,frob,q](int u, int v) {
        int f1=u%q; u/=q; int k1=u%13; int x1=u/13;
        int f2=v%q; v/=q; int k2=v%13; int x2=v/13;
        int fx2=x2; for (int i=0;i<f1;++i) fx2=frob[fx2];
        int x=add27(x1, mul27(p13[k1], fx2));
        int mult=(f1==0?1:(f1==1?3:9));
        return ((x*13+((k1+mult*k2)%13))*q+((f1+f2)%q));
    }; G.init(); return G;
}
Group build_SL3_odd_borel(int p, int lam, int k) {
    Group G; G.n = p*p*p*k*k;
    vector<int> pw(k, 1); for (int i=1;i<k;++i) pw[i]=(pw[i-1]*lam)%p;
    G.op_fn = [p,k,pw](int u, int v) {
        int b1=u%k; u/=k; int a1=u%k; u/=k; int z1=u%p; u/=p; int y1=u%p; int x1=u/p;
        int b2=v%k; v/=k; int a2=v%k; v/=k; int z2=v%p; v/=p; int y2=v%p; int x2=v/p;
        int c1=(2*k-a1-b1)%k, c2=(2*k-a2-b2)%k;
        int A1=pw[a1], B1=pw[b1], B2=pw[b2], C2=pw[c2];
        return (((( (A1*x2+x1*B2)%p * p + (B1*y2+y1*C2)%p )*p + (A1*z2+x1*y2+z1*C2)%p )*k + (a1+a2)%k)*k + (b1+b2)%k);
    }; G.init(); return G;
}

int main() {
    auto C3wrC3 = wreath_Cq(build_C(3), 3);
    // Outer involution of C3 wr C3: (v0,v1,v2; t) -> (v0, v2, v1; -t) and (-v0, -v2, -v1; -t)
    vector<int> w_aut1(81), w_aut2(81);
    for (int a=0;a<81;++a) {
        int t=a%3, u=a/3, v0=u%3, v1=(u/3)%3, v2=u/9;
        w_aut1[a] = ((v1*3+v2)*3+v0)*3 + (3-t)%3;
        w_aut2[a] = ((((3-v1)%3)*3+(3-v2)%3)*3+(3-v0)%3)*3 + (3-t)%3;
    }
    C3wrC3.scan_bn("C3 wr C3", {{"swap", w_aut1}, {"neg_swap", w_aut2}});

    auto U4 = build_U4(3);
    vector<int> u4_diag(729), u4_diag2(729);
    for (int u=0;u<729;++u) {
        int a[6], t=u; for (int i=5;i>=0;--i) { a[i]=t%3; t/=3; }
        // diag(1,-1,1,-1)
        int b[6] = {(3-a[0])%3, a[1], (3-a[2])%3, (3-a[3])%3, a[4], (3-a[5])%3};
        // diag(1,1,-1,-1): a01:+, a02:-, a03:-, a12:-, a13:-, a23:+
        int c[6] = {a[0], (3-a[1])%3, (3-a[2])%3, (3-a[3])%3, (3-a[4])%3, a[5]};
        int rb=0, rc=0; for (int i=0;i<6;++i) { rb=rb*3+b[i]; rc=rc*3+c[i]; }
        u4_diag[u] = rb; u4_diag2[u] = rc;
    }
    U4.scan_bn("U4(3)", {{"diag1-11-1", u4_diag}, {"diag11-1-1", u4_diag2}});

    auto H1029 = build_heis_rtimes_Ck(7, 2, 3, 1);
    vector<int> h_aut2(1029), h_aut2b(1029), h_aut6(1029);
    for (int a=0;a<1029;++a) {
        int t=a%3, z=(a/3)%7, y=(a/21)%7, x=a/147;
        h_aut2[a] = (((x*7 + (7-y)%7)*7 + (7-z)%7)*3 + t);
        h_aut2b[a] = ((((7-x)%7*7 + (7-y)%7)*7 + z)*3 + t);
        h_aut6[a] = ((((3*x)%7*7 + (3*y)%7)*7 + (2*z)%7)*3 + t);
    }
    H1029.scan_bn("7^{1+2}_+ rtimes C3 r=1", {{"inv_yz", h_aut2}, {"inv_xy", h_aut2b}, {"scale3", h_aut6}});

    auto MC4 = build_maxclass_3group(2);
    // Outer involution of M_4 \rtimes C_3: (a, b; t) -> (a - b, -b; -t)? Wait: w*(a,b)=(-b, a-b).
    // Conjugation of w -> w^2 = -1 - w: a + b*w -> a + b*(-1-w) = (a-b) - b*w!
    vector<int> mc_inv(243), mc_neg(243);
    for (int u=0;u<243;++u) {
        int t=u%3, b=(u/3)%9, a=u/27;
        mc_inv[u] = ((((a - b + 9)%9)*9 + (9 - b)%9)*3 + (3 - t)%3);
        mc_neg[u] = ((((9 - a)%9)*9 + (9 - b)%9)*3 + t);
    }
    MC4.scan_bn("MaxClass 3^5", {{"gal_inv", mc_inv}, {"neg", mc_neg}});

    auto MC6 = build_maxclass_3group(3);
    vector<int> mc6_inv(2187), mc6_neg(2187);
    for (int u=0;u<2187;++u) {
        int t=u%3, b=(u/3)%27, a=u/81;
        mc6_inv[u] = ((((a - b + 27)%27)*27 + (27 - b)%27)*3 + (3 - t)%3);
        mc6_neg[u] = ((((27 - a)%27)*27 + (27 - b)%27)*3 + t);
    }
    MC6.scan_bn("MaxClass 3^7", {{"gal_inv", mc6_inv}, {"neg", mc6_neg}});

    auto F351 = build_F27_rtimes_C13_C3(false);
    // Order-2 outer aut of F_27 \rtimes C_13: x -> -x, k -> k (fix=C_13)
    auto F1053 = build_F27_rtimes_C13_C3(true);
    F351.scan_bn("F27 rtimes C13");
    F1053.scan_bn("F27 rtimes (C13 rtimes C3)");

    auto SL7 = build_SL3_odd_borel(7, 2, 3);
    SL7.scan_bn("SL(3,7) odd Borel");

    return 0;
}

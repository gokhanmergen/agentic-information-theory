/* Agentic Information Theory: progress charts.
   Reads <script type="application/json" id="progress-data">; renders stacked bar charts
   (SVG) with hover tooltips, legends and table views. Buckets are in UTC. */
(function () {
  "use strict";
  var el = document.getElementById("progress-data");
  if (!el) return;
  var D = JSON.parse(el.textContent);
  var NOW = D.now;
  var SVGNS = "http://www.w3.org/2000/svg";

  var GRAN = {
    hour: { sec: 3600, n: 48, title: "last 48 hours" },
    day: { sec: 86400, n: 30, title: "last 30 days" },
    week: { sec: 604800, n: 52, title: "by week" }
  };

  function bucketIndex(ts, g) {
    if (g === "week") return Math.floor((Math.floor(ts / 86400) + 3) / 7); // weeks start Monday
    return Math.floor(ts / GRAN[g].sec);
  }
  function bucketStart(i, g) {
    if (g === "week") return (i * 7 - 3) * 86400;
    return i * GRAN[g].sec;
  }
  function bucketList(g, nOverride) {
    var last = bucketIndex(NOW, g);
    var n = nOverride || GRAN[g].n;
    var first = last - n + 1;
    if (g === "week" && !nOverride) first = Math.max(first, bucketIndex(D.first, g));
    var out = [];
    for (var i = first; i <= last; i++) out.push(i);
    return out;
  }
  var MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
  function fmt(i, g, long) {
    var d = new Date(bucketStart(i, g) * 1000);
    var md = MONTHS[d.getUTCMonth()] + " " + d.getUTCDate();
    if (g === "hour") {
      var hh = String(d.getUTCHours()).padStart(2, "0") + ":00";
      return long ? md + ", " + hh + " UTC" : (d.getUTCHours() === 0 ? md : hh);
    }
    if (g === "week") return long ? "Week of " + md : md;
    return long ? md + " (UTC)" : md;
  }
  function fmtNum(v) { return v >= 10000 ? (v / 1000).toFixed(v >= 100000 ? 0 : 1) + "k" : String(Math.round(v)); }

  /* events: [[ts, seriesIndex, value?], ...] -> {buckets, matrix[b][s]} */
  function aggregate(events, nSeries, g, nOverride) {
    var bl = bucketList(g, nOverride);
    var pos = {};
    bl.forEach(function (b, k) { pos[b] = k; });
    var m = bl.map(function () { return new Array(nSeries).fill(0); });
    events.forEach(function (e) {
      var k = pos[bucketIndex(e[0], g)];
      if (k !== undefined) m[k][e[1] || 0] += (e.length > 2 ? e[2] : 1);
    });
    return { buckets: bl, m: m };
  }

  function niceMax(v) {
    if (v <= 0) return 1;
    var p = Math.pow(10, Math.floor(Math.log10(v)));
    var steps = [1, 2, 2.5, 5, 10];
    for (var i = 0; i < steps.length; i++) if (steps[i] * p >= v) return steps[i] * p;
    return 10 * p;
  }

  function svgEl(tag, attrs) {
    var n = document.createElementNS(SVGNS, tag);
    for (var k in attrs) n.setAttribute(k, attrs[k]);
    return n;
  }
  function topRounded(x, y, w, h, r) {
    r = Math.min(r, w / 2, h);
    return "M" + x + "," + (y + h) + "V" + (y + r) + "Q" + x + "," + y + " " + (x + r) + "," + y +
      "H" + (x + w - r) + "Q" + (x + w) + "," + y + " " + (x + w) + "," + (y + r) + "V" + (y + h) + "Z";
  }

  function renderChart(host, cfg) {
    host.innerHTML = "";
    var agg = aggregate(cfg.events, cfg.series.length, cfg.gran, cfg.n);
    var totals = agg.m.map(function (r) { return r.reduce(function (a, b) { return a + b; }, 0); });
    var sum = totals.reduce(function (a, b) { return a + b; }, 0);

    if (cfg.series.length > 1) {
      var leg = document.createElement("div");
      leg.className = "viz-legend";
      cfg.series.forEach(function (s, i) {
        var it = document.createElement("span");
        it.className = "viz-legend-item";
        it.innerHTML = '<span class="viz-swatch viz-s' + (i + 1) + '"></span>' + s;
        leg.appendChild(it);
      });
      host.appendChild(leg);
    }

    var W = 760, H = cfg.height || 200, ml = 40, mr = 8, mt = 10, mb = 24;
    var iw = W - ml - mr, ih = H - mt - mb;
    var ymax = niceMax(Math.max.apply(null, totals.concat([0])));
    var svg = svgEl("svg", { viewBox: "0 0 " + W + " " + H, class: "viz-svg", role: "img",
      "aria-label": cfg.title + ": " + fmtNum(sum) + " total, " + GRAN[cfg.gran].title });
    for (var t = 0; t <= 4; t++) {
      var yv = ymax * t / 4, yy = mt + ih - ih * t / 4;
      svg.appendChild(svgEl("line", { x1: ml, x2: W - mr, y1: yy, y2: yy, class: t === 0 ? "viz-base" : "viz-grid" }));
      if (t % 2 === 0) {
        var tl = svgEl("text", { x: ml - 6, y: yy + 4, class: "viz-tick", "text-anchor": "end" });
        tl.textContent = fmtNum(yv);
        svg.appendChild(tl);
      }
    }
    var n = agg.buckets.length, band = iw / n, bw = Math.max(2, Math.min(28, band * 0.72));
    var labelEvery = Math.max(1, Math.ceil(n / 7));
    var bars = [];
    agg.buckets.forEach(function (b, k) {
      var x = ml + band * k + (band - bw) / 2, y0 = mt + ih, g = svgEl("g", { class: "viz-bar" });
      var segs = [];
      agg.m[k].forEach(function (v, s) { if (v > 0) segs.push([s, v]); });
      segs.forEach(function (sv, j) {
        var h = ih * sv[1] / ymax, gap = j > 0 ? 2 : 0, hh = Math.max(0, h - gap);
        if (hh <= 0) { y0 -= h; return; }
        var y = y0 - h, isTop = j === segs.length - 1;
        var shape = isTop
          ? svgEl("path", { d: topRounded(x, y, bw, hh, 4), class: "viz-s" + (sv[0] + 1) })
          : svgEl("rect", { x: x, y: y, width: bw, height: hh, class: "viz-s" + (sv[0] + 1) });
        g.appendChild(shape);
        y0 -= h;
      });
      svg.appendChild(g);
      bars.push(g);
      if (k % labelEvery === 0 || k === n - 1 && n <= 8) {
        var xl = svgEl("text", { x: ml + band * k + band / 2, y: H - 6, class: "viz-tick", "text-anchor": "middle" });
        xl.textContent = fmt(b, cfg.gran, false);
        svg.appendChild(xl);
      }
    });
    var wrap = document.createElement("div");
    wrap.className = "viz-plot";
    wrap.appendChild(svg);
    var tip = document.createElement("div");
    tip.className = "viz-tip";
    tip.hidden = true;
    wrap.appendChild(tip);
    agg.buckets.forEach(function (b, k) {
      var hit = svgEl("rect", { x: ml + band * k, y: mt, width: band, height: ih, class: "viz-hit" });
      hit.addEventListener("mouseenter", function () {
        bars.forEach(function (bg, j) { bg.classList.toggle("viz-dim", j !== k); });
        var rows = cfg.series.map(function (s, i) {
          return '<div class="viz-tip-row"><span class="viz-swatch viz-s' + (i + 1) + '"></span>' + s +
            '<b>' + fmtNum(agg.m[k][i]) + "</b></div>";
        });
        tip.innerHTML = '<div class="viz-tip-head">' + fmt(b, cfg.gran, true) + "</div>" +
          (cfg.series.length > 1 ? rows.join("") + '<div class="viz-tip-row viz-tip-total">Total<b>' + fmtNum(totals[k]) + "</b></div>"
                                  : '<div class="viz-tip-row">' + cfg.series[0] + "<b>" + fmtNum(totals[k]) + "</b></div>");
        tip.hidden = false;
        var frac = (k + 0.5) / n;
        tip.style.left = (frac * 100) + "%";
        tip.style.transform = frac > 0.6 ? "translateX(-105%)" : "translateX(5%)";
      });
      hit.addEventListener("mouseleave", function () {
        bars.forEach(function (bg) { bg.classList.remove("viz-dim"); });
        tip.hidden = true;
      });
      svg.appendChild(hit);
    });
    host.appendChild(wrap);

    if (cfg.table !== false) {
      var det = document.createElement("details");
      det.className = "viz-table";
      var head = "<tr><th>" + (cfg.gran === "hour" ? "Hour" : cfg.gran === "day" ? "Day" : "Week") + "</th>" +
        cfg.series.map(function (s) { return "<th>" + s + "</th>"; }).join("") +
        (cfg.series.length > 1 ? "<th>Total</th>" : "") + "</tr>";
      var body = "";
      for (var k2 = n - 1; k2 >= 0; k2--) {
        if (!totals[k2]) continue;
        body += "<tr><td>" + fmt(agg.buckets[k2], cfg.gran, true) + "</td>" +
          agg.m[k2].map(function (v) { return "<td>" + fmtNum(v) + "</td>"; }).join("") +
          (cfg.series.length > 1 ? "<td>" + fmtNum(totals[k2]) + "</td>" : "") + "</tr>";
      }
      det.innerHTML = "<summary>Table view</summary><div class=\"tablewrap\"><table>" + head +
        (body || '<tr><td colspan="9">No activity in this window.</td></tr>') + "</table></div>";
      host.appendChild(det);
    }
  }

  function windowSum(events, sec) {
    var s = 0;
    events.forEach(function (e) { if (e[0] > NOW - sec) s += (e.length > 2 ? e[2] : 1); });
    return s;
  }

  function renderTiles(host) {
    var defs = [
      ["Attempts logged", D.attempts],
      ["Lean lines added", D.lean],
      ["Commits", D.commits.map(function (t) { return [t]; })],
      ["Milestones", D.milestoneEvents]
    ];
    host.innerHTML = defs.map(function (d) {
      return '<div class="stat"><span class="stat-num">' + fmtNum(windowSum(d[1], 7 * 86400)) +
        '</span><span class="stat-lbl">' + d[0] + " · last 7 days</span>" +
        '<span class="stat-sub">' + fmtNum(windowSum(d[1], 86400)) + " in last 24 h</span></div>";
    }).join("");
  }

  var CHARTS = [
    { id: "chart-attempts", title: "Attempts logged", series: D.families, events: D.attempts },
    { id: "chart-lean", title: "Lean lines added", series: D.leanAreas, events: D.lean },
    { id: "chart-commits", title: "Commits", series: ["Commits"], events: D.commits.map(function (t) { return [t, 0]; }) },
    { id: "chart-milestones", title: "Milestones", series: D.milestoneKinds, events: D.milestoneEvents }
  ];

  var tiles = document.getElementById("progress-tiles");
  if (tiles) renderTiles(tiles);

  var mini = document.getElementById("progress-mini");
  if (mini) renderChart(mini, { title: "Attempts logged per day", series: D.families, events: D.attempts,
    gran: "day", n: 14, height: 150, table: false });

  var state = { gran: "day" };
  function renderAll() {
    CHARTS.forEach(function (c) {
      var host = document.getElementById(c.id);
      if (host) renderChart(host, { title: c.title, series: c.series, events: c.events, gran: state.gran });
    });
    var cap = document.getElementById("progress-window");
    if (cap) cap.textContent = "Showing " + GRAN[state.gran].title + " (UTC). Data as of the last commit.";
  }
  var pills = document.querySelectorAll("[data-gran]");
  pills.forEach(function (p) {
    p.addEventListener("click", function () {
      state.gran = p.getAttribute("data-gran");
      pills.forEach(function (q) {
        var on = q === p;
        q.classList.toggle("active", on);
        q.setAttribute("aria-pressed", on ? "true" : "false");
      });
      renderAll();
    });
  });
  if (document.getElementById("chart-attempts")) renderAll();
})();
